import AtgCheck.RouteChart

/-! Install the two arrays of actual reads over four moving
families of detour factors. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open Radix Event AtgCheck.Circuit
variable {K A V : Type}
namespace Bank
variable {B : Bank J K} {r t : ℕ} {P : Drawing}
variable {T : Labels (Letters r t)}

namespace Script
variable [Fintype J] [Fintype K] [Fintype A] (D : Script B A V T)

def clockA (r i : ℕ) := Time.A (r-i)
def clockB (single : Bool) (i : ℕ) := if single then Time.alone i else Time.B i

theorem first (g : Chart T P s) (small : D.Small s) :
    Series (D.execution P.single) P (T.bundle P.η).layout s
      (clockA r) (firstDates T) (D.readA P s) := by
  refine ⟨?_,?_,fun i => D.read_off _,fun i => rfl,fun i => D.available g small _⟩
  · intro i
    rw [readA,D.read_op]
    simp only [action,Operation.start,clockA]
    congr 1
    omega
  intro i
  rw [readA,D.read_op]
  rfl

theorem second (g : Chart T P s) (small : D.Small s) :
    Series (D.execution P.single) P (T.bundle P.η).layout s
      (clockB P.single) (lastDates T) (D.readB P s) := by
  refine ⟨?_,?_,fun i => D.read_off _,fun i => rfl,fun i => D.available g small _⟩
  · intro i
    rw [readB,D.read_op]
    cases P.single <;> rfl
  intro i
  rw [readB,D.read_op]
  cases P.single <;> rfl

def pauseF (B : Bank J K) (A V : Type) (T : Labels (Letters r t)) (P : Drawing) (s : ℝ) :
    B.Tick A V T.Entry :=
  B.packet P s r none (2/3-P.δ) (endCut s (2/3-P.δ)) (hub P.η P.δ)

def pauseE (B : Bank J K) (A V : Type) (T : Labels (Letters r t)) (P : Drawing) (s : ℝ) :
    B.Tick A V T.Entry :=
  B.packet P s (r+1) none (2/3) (endCut s (2/3)) (line P.η (2/3))

omit [Fintype J] [Fintype K] [Fintype A] in
lemma pauseF_op :
    (D.execution P.single).op (pauseF B A V T P s) = .resetF := by
  simp [execution,pauseF,packet,eventCode]

omit [Fintype J] [Fintype K] [Fintype A] in
lemma pauseE_op :
    (D.execution P.single).op (pauseE B A V T P s) = .resetE := by
  simp [execution,pauseE,packet,eventCode]

lemma readyF (g : Chart T P s) (two : P.single = false) :
    Ready (D.execution P.single) P (T.bundle P.η).layout s (pauseF B A V T P s) := by
  constructor
  · rw [D.pauseF_op]
    simp [Tied,execution,pauseF,packet,Original]
  · exact fun _ _ _ _ => rfl
  · rw [D.pauseF_op,Operation.count]
    have sp : 0 < s := by linarith [g.large]
    simp only [Nat.cast_zero]
    positivity
  · rw [D.pauseF_op]
    exact B.siteF two
  · exact packet_placed g.large g.between.1 (by unfold beginCut endCut;linarith) g.between.2.1
  · exact fun _ _ _ _ _ _ => rfl
  intro _ h
  cases h

lemma readyE (g : Chart T P s) (two : P.single = false) :
    Ready (D.execution P.single) P (T.bundle P.η).layout s (pauseE B A V T P s) := by
  constructor
  · rw [D.pauseE_op]
    simp [Tied,execution,pauseE,packet,Original]
  · exact fun _ _ _ _ => rfl
  · rw [D.pauseE_op,Operation.count,Nat.cast_one]
    have sp : 0 < s := by linarith [g.large]
    linarith only [show 0 ≤ s^5 by positivity]
  · rw [D.pauseE_op]
    exact B.siteB two le_rfl (by norm_num) _ (.inl rfl)
  · exact packet_placed g.large g.between.2.2.1
      (by unfold beginCut endCut;linarith) g.between.2.2.2
  · exact fun _ _ _ _ _ _ => rfl
  intro _ h
  cases h

end Script
end Bank
end AtgCheck.Route
