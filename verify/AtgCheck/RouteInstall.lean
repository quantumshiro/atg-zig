import AtgCheck.RouteCalendar

/-! The plan and its implementation are computed from the original
read presentation, alphabet sizes and output abscissas. -/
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
variable [Fintype J]

def cluster (T : Labels (Letters r t)) (f : I → Letters r t) : Cluster I :=
  ⟨fun i => T.pos (f i),fun i => bits (T.alphabet (f i)),fun _ => bits_nonneg _⟩

def plan (B : Bank J K) (A : Type) (T : Labels (Letters r t)) : Plan where
  m := B.memory A
  d := B.detours A
  left := r
  right := t
  A := cluster T Sum.inl
  B := cluster T Sum.inr
  last := lastIn (1/3) (firstDates T)
  shared := bits T.shared

lemma formats (B : Bank J K) (A : Type) (T : Labels (Letters r t)) :
    (B.plan A T).Realized T :=
  ⟨rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

structure Regular (B : Bank J K) (s : ℝ) (j a e p : ℕ) : Prop where
  size : (3:ℝ) ≤ j
  scale : s ≤ (j:ℝ)^e
  count : (Fintype.card J:ℝ)+2 ≤ (j:ℝ)^a
  control : ∀ i, Chosen (j^p) (j^radices a e) (B.controller i)
  follow : ∀ i, Chosen (j^p) (j^radices a e) (B.follower i)

namespace Script
variable [Fintype K] [Fintype A] (D : Script B A V T)
variable {j a e p : ℕ}

lemma all_assignments (g : Chart T P s) (small : D.Small s) (reg : B.Regular s j a e p)
    (v : V → ℂ) :
    Event.Ordered (B.ports A) s (D.program P s) (Event.present v) := by
  have h := D.calendar g small
  exact Execution.smooth v g.large h.execution reg.size reg.scale reg.count reg.control
    reg.follow h.rank

lemma inner (g : Chart T P s) (small : D.Small s) :
    ∀ u ∈ (D.product P.single).stages, u.rank ≤ Fintype.card (B.Store A) := by
  rw [← D.factors P s]
  exact (D.calendar g small).width g.large

variable [Nonempty K] [Nonempty A]

theorem implements (g : Chart T P s) (small : D.Small s)
    (ht : P.η = height s (B.memory A).total) {cost : ℝ}
    (price : total (B.ports A) (B.unitCost P) ≤ cost) :
    Plan.Implements (F:=B.plan A T) T s cost (B.ports A) (D.product P.single)
      (D.program P s) := by
  have h := D.calendar g small
  refine ⟨B.formats A T,B.memory_size,D.factors P s,D.stages _,?_,?_,?_,?_,
    (h.fare g.large).trans price⟩
  · exact (D.count P s).trans_le (Nat.add_le_add le_rfl (by split <;> decide))
  · intro x y eq i
    exact congrArg (D.input i) eq
  · intro x y eq i
    exact congrArg (fun z => D.out z i) eq
  have loc := h.locations g.large (ht.trans (congrArg (height s) B.memory_size.symm))
  rw [ht] at loc
  exact loc

end Script
end Bank
end AtgCheck.Route
