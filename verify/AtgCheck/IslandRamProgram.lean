import AtgCheck.IslandRamMenu

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! The cap takes the maximum over alternatives in a graph block,
then adds over blocks. It needs one additional step to halt. -/
lemma Dispatch.equal_time {n : ℕ} {P : Fin n → Type} {f : (i : Fin n) → P i → Tape}
    (c : Fin n → Code) (i : Fin n) (p q : P i) (h : (f i p).length = (f i q).length) :
    (choices c f ⟨i,p⟩).length = (choices c f ⟨i,q⟩).length := by
  match n with
  | 0 => exact Fin.elim0 i
  | 1 => exact h
  | _+2 => simp only [choices,encode,List.length_append,h]

variable {n b base : ℕ} {m : Mem}

namespace Menu
variable (x : Menu b)

def time := if x.count=0 then 1 else
  univ.sup (fun i => (x.tape ⟨i,fun _ => false⟩).length)

theorem bound (p : x.Choice) : (x.tape p).length ≤ x.time := by
  obtain ⟨i,w⟩ := p
  have h : x.count ≠ 0 := (Fin.pos i).ne'
  rw [time,if_neg h]
  have e : (x.tape ⟨i,w⟩).length = (x.tape ⟨i,fun _ => false⟩).length :=
    Dispatch.equal_time _ _ _ _ ((x.engine i).duration w)
  rw [e]
  exact Finset.le_sup (f:=fun j => (x.tape ⟨j,fun _ => false⟩).length) (mem_univ i)
end Menu

namespace Program
variable (x : Fin n → Menu b)
abbrev Path := ∀ i, (x i).Choice

def tape (p : Path x) := (List.ofFn fun i => (x i).tape (p i)).flatten
def instructions := (List.ofFn fun i => (x i).instructions).flatten
def score (p : Path x) := ∏ i, (x i).score (p i)
def duration := ∑ i, (x i).time

theorem bound (p : Path x) : (tape x p).length ≤ duration x := by
  induction n with
  | zero => simp [tape,duration]
  | succ n ih =>
    rw [duration,Fin.sum_univ_succ,tape,List.ofFn_succ,List.flatten_cons,List.length_append]
    exact Nat.add_le_add ((x 0).bound (p 0))
      (ih (fun i => x i.succ) (fun i => p i.succ))

def Ready (base : ℕ) (m : Mem) := ∀ i, (x i).Ready base m

theorem exact (ready : Ready x base m) :
    Exact b (instructions x) (tape x) (score x) (Below base m) (fun _ => Below base m) := by
  induction n with
  | zero =>
    let e : Path x ≃ Unit := Equiv.equivPUnit _
    have z := (Exact.empty (b:=b) (Below base m)).pull e
    rw [instructions,List.ofFn_zero]
    exact z.change (fun p => by simp [tape]) (fun p => by simp [score]) (fun _ _ h => h)
  | succ n ih =>
    let y (i : Fin n) := x i.succ
    let e := (Fin.consEquiv (fun i => (x i).Choice)).symm
    have h₁ := (x 0).exact (ready 0)
    have h₂ := ih y (fun i => ready i.succ)
    have all := h₁.seq (g:=tape y) (w:=fun _ => score y)
      (v:=fun _ _ => Below base m) (fun _ => h₂)
    rw [instructions,List.ofFn_succ,List.flatten_cons]
    apply (all.pull e).change
    · intro p
      conv_rhs => rw [tape,List.ofFn_succ,List.flatten_cons]
      rfl
    · intro p
      conv_rhs => rw [score,Fin.prod_univ_succ]
      rfl
    exact fun _ _ r => r

lemma sum : (∑ p, score x p) = ∏ i, (x i).signed := by
  unfold score
  rw [← Fintype.prod_sum (fun i p => (x i).score p)]
  exact prod_congr rfl fun i _ => (x i).value

lemma count : (∑ p, |score x p|) = ∏ i, (x i).paths := by
  simp only [score,abs_prod]
  rw [← Fintype.prod_sum (fun i p => |(x i).score p|)]
  exact prod_congr rfl fun i _ => (x i).population

def run (s : State) {steps : ℕ} (g : Slots b steps) :=
  IslandRam.run b s (Exact.halt (instructions x)) g.tape

theorem contraction {steps : ℕ} (ready : Ready x base m) (time : duration x < steps)
    {s : State} (h : Below base m s) :
    (∑ g : Slots b steps, run x s g) = ∏ i, (x i).signed ∧
    (∑ g : Slots b steps, |run x s g|) = ∏ i, (x i).paths := by
  have z := exact x ready
  have cap := fun p => (bound x p).trans_lt time
  exact ⟨(z.total cap h id rfl).trans (sum x),
    (z.total cap h (|·|) abs_zero).trans (count x)⟩
end Program
end AtgCheck.IslandRam
