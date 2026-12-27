import AtgCheck.IslandRamWords

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! The forward instruction subset used by the direct compiler.
A relative jump drops words from the rest of the instruction stream.
The guard is the jump to the terminal rejection instruction. -/

abbrev Mem := ℕ → ℕ
abbrev Tape := List ℕ
def zeros (n : ℕ) : Tape := List.replicate n 0

structure State where
  acc : ℕ
  mem : Mem

inductive Act
  | lit (v : ℕ)
  | load (i : ℕ)
  | follow (i : ℕ)
  | store (i : ℕ)
  | add (i : ℕ)
  | sub (i : ℕ)
  | band (i : ℕ)
  | bor (i : ℕ)
  | shl (k : ℕ)
  | shr (k : ℕ)
  | sign
  | guard

inductive Op
  | act (i : Act)
  | guess
  | branch (k : ℕ)
  | reject
  | accept

abbrev Code := List Op

def State.put (s : State) (x : ℕ) : State := ⟨x,s.mem⟩

def State.update (s : State) (b : ℕ) : Act → State
  | .lit v => s.put v
  | .load i => s.put (s.mem i)
  | .follow i => s.put (s.mem (s.mem i))
  | .store i => ⟨s.acc,Function.update s.mem i s.acc⟩
  | .add i => s.put ((s.acc + s.mem i) % 2^b)
  | .sub i => s.put ((s.acc + 2^b - s.mem i) % 2^b)
  | .band i => s.put (s.acc &&& s.mem i)
  | .bor i => s.put (s.acc ||| s.mem i)
  | .shl k => s.put ((s.acc <<< k) % 2^b)
  | .shr k => s.put (s.acc >>> k)
  | .sign | .guard => s

def State.weight (s : State) : Act → ℤ
  | .sign => if s.acc % 2 = 1 then -1 else 1
  | .guard => if s.acc = 0 then 0 else 1
  | _ => 1

def jump (s : State) (k : ℕ) (c : Code) := if s.acc = 0 then c.drop k else c

def run (b : ℕ) (s : State) (c : Code) : Tape → ℤ
  | [] => 0
  | g::tail =>
    match c with
    | [] => 0
    | .guess::next => if g < 2^b then run b (s.put g) next tail else 0
    | .reject::_ => 0
    | .accept::_ => if g::tail = zeros (tail.length+1) then 1 else 0
    | .act i::next =>
      if g = 0 then s.weight i * run b (s.update b i) next tail else 0
    | .branch n::next => if g = 0 then run b s (jump s n next) tail else 0

def linear (a : List Act) : Code := a.map Op.act
def state (b : ℕ) (s : State) : List Act → State
  | [] => s
  | i::is => state b (s.update b i) is

def weight (b : ℕ) (s : State) : List Act → ℤ
  | [] => 1
  | i::is => s.weight i * weight b (s.update b i) is

variable {b : ℕ} {s : State} {c : Code} {tail : Tape}

lemma zeros_cons (n : ℕ) : zeros (n+1) = 0 :: zeros n := List.replicate_succ

lemma zeros_add (m n : ℕ) : zeros (m+n) = zeros m ++ zeros n :=
  List.replicate_add _ _ _

@[simp] lemma zeros_length (n : ℕ) : (zeros n).length = n := List.length_replicate ..

lemma reject (g : Tape) : run b s (.reject::c) g = 0 := by cases g <;> rfl

lemma accept (g : Tape) : run b s (.accept::c) (0::g) =
    if g = zeros g.length then 1 else 0 := by
  simp only [run,zeros_cons,List.cons.injEq,true_and]

lemma linear_append (u v : List Act) : linear (u++v) = linear u ++ linear v :=
  List.map_append

lemma state_append (s : State) (u v : List Act) :
    state b s (u++v) = state b (state b s u) v := by
  induction u generalizing s <;> simp_all [state]

lemma weight_append (s : State) (u v : List Act) :
    weight b s (u++v) = weight b s u * weight b (state b s u) v := by
  induction u generalizing s <;> simp_all [weight,state,mul_assoc]

theorem execute (a : List Act) :
    run b s (linear a ++ c) (zeros a.length ++ tail) =
      weight b s a * run b (state b s a) c tail := by
  induction a generalizing s with
  | nil => simp [linear,zeros,weight,state]
  | cons i xs ih =>
    rw [show linear (i::xs) = .act i::linear xs from rfl,
      List.cons_append,List.length_cons,zeros_cons,List.cons_append,run,if_pos rfl,
      ih,weight,state,mul_assoc]

theorem consume {a : List Act} {g : Tape} (ok : run b s (linear a++c) g ≠ 0) :
    ∃ t, g = zeros a.length ++ t := by
  induction a generalizing s g with
  | nil => exact ⟨g,rfl⟩
  | cons i xs ih =>
    cases g with
    | nil => exact (ok rfl).elim
    | cons v g =>
      rw [show linear (i::xs) = .act i::linear xs from rfl,List.cons_append,run] at ok
      split at ok
      · rename_i h
        obtain ⟨t,rfl⟩ := ih (right_ne_zero_of_mul ok)
        exact ⟨t,by rw [List.length_cons,zeros_cons,List.cons_append,h]⟩
      exact (ok rfl).elim

end AtgCheck.IslandRam
