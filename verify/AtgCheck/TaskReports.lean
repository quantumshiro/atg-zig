import AtgCheck.TaskPadding

/-! Splitting a computation over public and private records preserves
the sign and every other additive statistic. Later reports may depend
on decisions made using earlier reports. -/
noncomputable section
namespace AtgCheck.Tasks
open Finset
open scoped Classical
variable {P X M T D : Type}
variable {I B R G A : Type}

structure Reports (I B R G : Type) where
  localData : I → B → R
  globalData : (B → R) → G
  accept : G → (B → R) → Prop

namespace Reports
variable (r : Reports I B R G)

def issued (ξ : G) (τ : B → R) := r.accept ξ τ ∧ r.globalData τ = ξ
def checked (i : I) (τ : B → R) := ∀ b, τ b = r.localData i b

lemma forced {i : I} {ξ : G} {τ : B → R} (p : r.issued ξ τ) (q : r.checked i τ) :
    τ = r.localData i ∧ ξ = r.globalData (r.localData i) :=
  ⟨funext q,p.2.symm.trans (congrArg r.globalData (funext q))⟩

def term [Zero A] (f : I → G → (B → R) → A) (i : I) (ξ : G) (τ : B → R) :=
  if r.issued ξ τ ∧ r.checked i τ then f i ξ τ else 0

def actual [Zero A] (f : I → G → (B → R) → A) (i : I) :=
  let τ := r.localData i
  let ξ := r.globalData τ
  if r.accept ξ τ then f i ξ τ else 0

variable [Fintype B] [Fintype G] [Fintype R] [AddCommMonoid A]

theorem per_path (f : I → G → (B → R) → A) (i : I) :
    ∑ ξ, ∑ τ, r.term f i ξ τ = r.actual f i := by
  rw [Fintype.sum_eq_single (r.globalData (r.localData i))]
  · rw [Fintype.sum_eq_single (r.localData i)]
    · simp [term,actual,issued,checked]
    intro τ ne
    exact if_neg fun h => ne (r.forced h.1 h.2).1
  intro ξ ne
  exact sum_eq_zero fun τ _ => if_neg fun h => ne (r.forced h.1 h.2).2

/-- Public plans can be issued before checking the lane records. A
rejected task contributes zero and each surviving term occurs once. -/
theorem exchange [Fintype I] (f : I → G → (B → R) → A) :
    ∑ ξ, ∑ τ, ∑ i, r.term f i ξ τ = ∑ i, r.actual f i := by
  simp_rw [← r.per_path f]
  rw [sum_comm (f:=fun i ξ => ∑ τ, r.term f i ξ τ)]
  exact sum_congr rfl fun _ _ => sum_comm

end Reports
end AtgCheck.Tasks
