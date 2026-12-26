import AtgCheck.FeedbackFlows

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

namespace Balance

/-! Coordinates of the job table. R is the number of rail intervals
per direction and processor. Each interval has Q consecutive rails.
A job is fixed before its internal bits and its side trace are guessed. -/

abbrev Coord (k : ℕ) := Fin k ⊕ Unit ⊕ Bool
abbrev RailID (T R : ℕ) := Fin T × Fin R

structure Jobs (I : Type) (k T R : ℕ) where
  work : I → ℕ
  auxiliary : I → ℕ
  links : I → I → ℕ
  task : Fin k → RailID T R → I

namespace Jobs
open Relay Messages
variable {I : Type} {k T R Q : ℕ} [Fintype I]
variable (j : Jobs I k T R)

def coord (Q : ℕ) (i : I) : Coord k → ℕ
  | .inl d => (univ.filter fun x => j.task d x = i).card * Q
  | .inr (.inl _) => j.work i
  | .inr (.inr false) => loadAt j.links i
  | .inr (.inr true) => j.auxiliary i

theorem mass {A B : Type} [Fintype A] [Fintype B] (t : A → B) (s : Finset B) :
    ∑ i ∈ s, (univ.filter fun x => t x = i).card = (univ.filter fun x => t x ∈ s).card := by
  have h := card_eq_sum_card_fiberwise (s:=univ.filter fun x => t x ∈ s)
    (t:=s) (f:=t) (fun x h => (mem_filter.mp h).2)
  rw [h]
  apply sum_congr rfl
  intro i hi
  congr 1
  ext x
  simp
  grind

theorem rails (Q : ℕ) (d : Fin k) :
    ∑ i, j.coord Q i (.inl d) = T*R*Q := by
  simp only [coord,←sum_mul,mass]
  simp [RailID]

theorem rail_mean [NeZero T] (Q : ℕ) (d : Fin k) :
    mean T (fun i => (j.coord Q i (.inl d):ℝ)) = R*Q := by
  rw [mean,←Nat.cast_sum,j.rails,Nat.cast_mul,Nat.cast_mul,mul_assoc,
    mul_div_cancel_left₀ _ (Nat.cast_pos.mpr (NeZero.pos T)).ne']

def old (a : I → Fin T) (d : Fin k) := a ∘ j.task d

theorem count (Q : ℕ) (a : I → Fin T) (u : Fin T) (d : Fin k) :
    ∑ i ∈ set a u, j.coord Q i (.inl d) = (set (j.old a d) u).card * Q := by
  simp only [coord,←sum_mul,mass]
  simp [Relay.set,old]
  exact Or.inl rfl

/-- One assignment for every direction, using an exact number of
intervals on each processor and moving only excess intervals. -/
def assigned (a : I → Fin T) (f : Fin k → Assignment (RailID T R) T R) :=
  ∀ d u, (set (after (f d)) u).card = R ∧
    (moved (j.old a d) (f d) u:ℝ) = |((set (j.old a d) u).card:ℝ)-R|

omit [Fintype I] in
theorem move (a : I → Fin T) : ∃ f, j.assigned a f := by
  choose f h using fun d => Relay.assign (p:=R) (j.old a d)
    (by simp [RailID])
  exact ⟨f,h⟩

theorem difference {a : I → Fin T} {f : Fin k → Assignment (RailID T R) T R}
    (ok : j.assigned a f) (u : Fin T) (d : Fin k) :
    ∀ Q : ℕ, ((moved (j.old a d) (f d) u:ℝ)*Q) =
      |(∑ i ∈ set a u, (j.coord Q i (.inl d):ℝ))-R*Q| := by
  intro Q
  rw [(ok d u).2,←Nat.cast_sum,j.count,Nat.cast_mul,←sub_mul,abs_mul,
    abs_of_nonneg (a:=(Q:ℝ)) (Nat.cast_nonneg Q)]

end Jobs
end Balance
end AtgCheck.Feedback
