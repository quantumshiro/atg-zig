import AtgCheck.FeedbackDispatch

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

namespace Router
open Equiv

/-! Local control distribution takes one XOR displacement per bit.
Transposition exchanges a row bit and column bit at each step. -/

open Binary
variable {n : ℕ}

def active (s : Finset (Fin n)) (x : Address n) := ∀ j, j ∉ s → x j = false

lemma spread (s : Finset (Fin n)) (i : Fin n) (x : Address n) :
    active (insert i s) x ↔ active s x ∨ active s (toggle i x) := by
  constructor
  · intro h
    by_cases e : x i = false
    · left
      intro j hj
      by_cases k : j = i
      · rwa [k]
      exact h j (by simp [hj,k])
    right
    intro j hj
    by_cases k : j = i
    · simp [toggle,k,Bool.eq_true_of_not_eq_false e]
    simp [toggle,k,h j (by simp [hj,k])]
  rintro (h|h) j hj
  · exact h j (fun e => hj (mem_insert_of_mem e))
  have ne : j ≠ i := by intro e; exact hj (mem_insert.mpr (.inl e))
  simpa [toggle,ne] using h j (fun e => hj (mem_insert_of_mem e))

def pulse (u : Bool) : List (Fin n) → Address n → Bool
  | [],x => if x = fun _ => false then u else false
  | i::l,x => pulse u l x || pulse u l (toggle i x)

lemma pulse_ok (u : Bool) (l : List (Fin n)) (x : Address n) :
    pulse u l x = true ↔ u = true ∧ active l.toFinset x := by
  induction l generalizing x with
  | nil =>
    simp only [pulse,List.toFinset_nil,active,notMem_empty,not_false_eq_true,true_implies]
    by_cases e : x = fun _ => false
    · simp [e]
    have z : ¬∀ j, x j = false := fun h => e (funext h)
    simp [e,z]
  | cons i l ih =>
    rw [pulse,Bool.or_eq_true, ih, ih,List.toFinset_cons,spread]
    tauto

theorem broadcast (u : Bool) (x : Address n) : pulse u (List.finRange n) x = u := by
  rw [Bool.eq_iff_iff,pulse_ok]
  simp [active]

def mix (s : Finset (Fin n)) (x y : Address n) : Address n :=
  fun i => if i ∈ s then y i else x i

def crossBit (i : Fin n) (x y : Address n) :=
  if x i = y i then (x,y) else (toggle i x,toggle i y)

lemma mix_next (s : Finset (Fin n)) {i : Fin n} (hi : i ∉ s) (x y : Address n) :
    crossBit i (mix s x y) (mix s y x) =
      (mix (insert i s) x y,mix (insert i s) y x) := by
  rw [crossBit]
  by_cases eq : x i = y i
  · rw [if_pos (by simp [mix,hi,eq])]
    apply Prod.ext <;> funext j <;> by_cases e : j = i <;> simp [mix,e,hi,eq]
  rw [if_neg (by simp [mix,hi,eq])]
  apply Prod.ext
  · funext j
    by_cases e : j = i
    · simp [mix,e,toggle,hi]
      exact (Bool.not_eq.mpr (Ne.symm eq)).symm
    simp [mix,e,toggle]
  funext j
  by_cases e : j = i
  · simp [mix,e,toggle,hi]
    exact (Bool.not_eq.mpr eq).symm
  simp [mix,e,toggle]

def exchange : List (Fin n) → Address n × Address n → Address n × Address n
  | [],p => p
  | i::l,p => let y := exchange l p; crossBit i y.1 y.2

lemma exchange_ok (l : List (Fin n)) (h : l.Nodup) (x y : Address n) :
    exchange l (x,y) = (mix l.toFinset x y,mix l.toFinset y x) := by
  induction l with
  | nil => simp [exchange,mix,funext_iff]
  | cons i l ih =>
    rw [exchange,ih h.of_cons,List.toFinset_cons]
    exact mix_next _ (by simpa using (List.nodup_cons.mp h).1) _ _

theorem transpose (x y : Address n) :
    exchange (List.finRange n) (x,y) = (y,x) := by
  rw [exchange_ok _ (List.nodup_finRange n)]
  simp [mix,funext_iff]

end Router
end AtgCheck.Feedback
