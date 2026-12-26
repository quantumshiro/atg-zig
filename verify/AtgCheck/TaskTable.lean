import AtgCheck.TaskTrie

/-! Dictionary values. Evaluate the bottom replicas in leg-major order.
All internal sums are taken before extracting a common signed level. -/
namespace AtgCheck.Tasks
open Finset

def unit (z : ℤ) : Prop := -1 ≤ z ∧ z ≤ 1

lemma unit_mul {x y : ℤ} (h : unit x) (g : unit y) : unit (x*y) := by
  unfold unit at *
  constructor <;> nlinarith

lemma unit_prod {α : Type} (f : α → ℤ) (h : ∀ i, unit (f i)) (l : List α) :
    unit ((l.map f).prod) := by
  induction l with
  | nil => simp [unit]
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons]
    exact unit_mul (h i) ih

structure Table where
  width : ℕ
  eval : Bits → ℤ
  valid : ∀ x, unit (eval x)

def address (a : Bits) := a.foldl (fun n b => 2*n+b.toNat) 0

def Leaf.input (p : Leaf) (xs : Bits) (r : ℕ) : Bits :=
  (List.range p.1).map fun i =>
    xs.getD (i*p.2.1 + (r ^^^ p.2.2.1.val.getD i 0)) false

def Leaf.entry (p : Leaf) (xs : Bits) (r : ℕ) :=
  let row := if p.2.2.2.1 then 0 else r
  numeral (p.2.2.2.2.val.getD (row*2^p.1+address (Leaf.input p xs r)) none)

lemma Leaf.unit_entry (p : Leaf) (xs : Bits) (r : ℕ) : unit (Leaf.entry p xs r) := by
  have e (d : Digit) : unit (numeral d) := by
    unfold unit
    cases d with
    | none => decide
    | some b => cases b <;> decide
  exact e _

def bottom (width : ℕ) (p : Leaf) : Table where
  width := width
  eval xs := ((List.range p.2.1).map (Leaf.entry p xs)).prod
  valid xs := unit_prod _ (Leaf.unit_entry p xs) _

def route (xs : Bits) (bound : ℕ) (s : Slice) : Bits :=
  (List.range s.2.2.1).map fun i =>
    let j := s.2.1 + (i ^^^ s.2.2.2)
    match s.1 with
    | (false,false) => xs.getD j false
    | (false,true) => bound.testBit j
    | (true,b) => b

def factor (xs : Bits) (bound : ℕ) (p : Table × List Slice) :=
  p.1.eval (p.2.flatMap (route xs bound))

def total (k : ℕ) (children : List (Table × List Slice)) (xs : Bits) : ℤ :=
  ∑ b ∈ range (2^k), (children.map (factor xs b)).prod

theorem total_bound (k : ℕ) (children : List (Table × List Slice)) (xs : Bits) :
    |total k children xs| ≤ 2^k := by
  have h (b : ℕ) : |(children.map (factor xs b)).prod| ≤ 1 :=
    abs_le.mpr (unit_prod _ (fun p => p.1.valid _) _)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s:=range (2^k)) (fun i _ => h i)

def gate (width k level : ℕ) (children : List (Table × List Slice)) : Table where
  width := width
  eval xs := Planes.signed (total k children xs) level
  valid xs := by
    have h := Planes.ternary (total k children xs) level
    simp only [mem_insert,mem_singleton] at h
    unfold unit
    omega

theorem reassemble (width k : ℕ) (children : List (Table × List Slice)) (xs : Bits) :
    ∑ j ∈ range (k+1), (2:ℤ)^j*(gate width k j children).eval xs = total k children xs := by
  have h : ((total k children xs).natAbs:ℤ) < (2:ℤ)^(k+1) := by
    rw [Int.natCast_natAbs,pow_succ]
    linarith only [total_bound k children xs,show (0:ℤ)<2^k by positivity]
  exact Planes.restore (by exact_mod_cast h)

end AtgCheck.Tasks
