import AtgCheck.AppScoredBodyConfidence

/-! Certificate for the upper envelope on a line. Retain a nonempty
subsequence of distinct slopes with increasing crossings. Every
discarded line lies below a point or a chord of the retained list. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

namespace Envelope

structure Line where
  m : ℝ
  t : ℝ

def Line.atZ (a : Line) (z : ℝ) := a.m * z + a.t

def cross (a b : Line) := (a.t - b.t) / (b.m - a.m)

def roof : Line → List Line → ℝ → ℝ
  | a, [], z => a.atZ z
  | a, b::u, z => max (a.atZ z) (roof b u z)

def valid : Line → List Line → Prop
  | _, [] => True
  | a, b::u => a.m < b.m ∧ (∀ c v, u = c::v → cross a b ≤ cross b c) ∧ valid b u

def Below (x a b : Line) :=
  (x.m = a.m ∧ x.t ≤ a.t) ∨
  (a.m < b.m ∧ a.m ≤ x.m ∧ x.m ≤ b.m ∧
    x.t * (b.m - a.m) ≤ (b.m - x.m) * a.t + (x.m - a.m) * b.t)

lemma Below.bound {x a b : Line} (h : Below x a b) (z : ℝ) :
    x.atZ z ≤ max (a.atZ z) (b.atZ z) := by
  rcases h with ⟨g,l⟩|⟨g,u,v,l⟩
  · exact le_max_of_le_left (by unfold Line.atZ; rw [g]; gcongr)
  let p := max (a.atZ z) (b.atZ z)
  have h₁ : (b.m - x.m) * a.atZ z ≤ (b.m - x.m) * p :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
  have h₂ : (x.m - a.m) * b.atZ z ≤ (x.m - a.m) * p :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
  change _ ≤ p
  rw [← mul_le_mul_iff_left₀ (sub_pos.mpr g)]
  unfold Line.atZ at h₁ h₂ ⊢
  linarith

lemma peak (a : Line) (u : List Line) (z : ℝ) :
    ∃ x ∈ a::u, roof a u z = x.atZ z := by
  induction u generalizing a with
  | nil => exact ⟨a,by simp,rfl⟩
  | cons b v ih =>
    obtain ⟨x,hx,t⟩ := ih b
    rw [roof]
    rcases le_total (a.atZ z) (roof b v z) with h|h
    · exact ⟨x,List.mem_cons_of_mem _ hx,(max_eq_right h).trans t⟩
    exact ⟨a,List.mem_cons_self ..,max_eq_left h⟩

lemma under {x a : Line} {u : List Line} (h : x ∈ a::u) (z : ℝ) :
    x.atZ z ≤ roof a u z := by
  induction u generalizing a with
  | nil =>
    obtain rfl := List.mem_singleton.mp h
    exact le_rfl
  | cons b v ih =>
    rw [roof]
    rcases List.mem_cons.mp h with e|g
    · rw [e]; exact le_max_left _ _
    exact le_max_of_le_right (ih g)

variable {a b : Line} {u : List Line} {z : ℝ}

lemma cross_eq (h : a.m < b.m) (z : ℝ) :
    a.atZ z - b.atZ z = (b.m - a.m) * (cross a b - z) := by
  rw [mul_sub,cross,mul_div_cancel₀ _ (sub_pos.mpr h).ne']
  unfold Line.atZ
  ring

lemma head (h : valid a (b::u)) (j : z ≤ cross a b) : roof a (b::u) z = a.atZ z := by
  induction u generalizing a b with
  | nil =>
    rw [roof,roof,max_eq_left]
    rw [← sub_nonneg,cross_eq h.1]
    exact mul_nonneg (sub_nonneg.mpr h.1.le) (sub_nonneg.mpr j)
  | cons c v ih =>
    rw [roof,ih h.2.2 (j.trans (h.2.1 c v rfl)),max_eq_left]
    rw [← sub_nonneg,cross_eq h.1]
    exact mul_nonneg (sub_nonneg.mpr h.1.le) (sub_nonneg.mpr j)

theorem hinge (h : valid a (b::u)) (z : ℝ) :
    roof a (b::u) z =
      roof b u z + (b.m-a.m) * max 0 (cross a b-z) := by
  rcases le_total z (cross a b) with j|j
  · rw [max_eq_right (sub_nonneg.mpr j),← cross_eq h.1,head h j]
    have t : roof b u z = b.atZ z := by
      cases u with
      | nil => rfl
      | cons c v => exact head h.2.2 (j.trans (h.2.1 c v rfl))
    rw [t,add_sub_cancel]
  rw [max_eq_left (sub_nonpos.mpr j),mul_zero,add_zero,roof,max_eq_right]
  refine le_trans ?_ (under (List.mem_cons_self ..) z)
  rw [← sub_nonpos,cross_eq h.1]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.1.le) (sub_nonpos.mpr j)

end Envelope
end AtgCheck.Scored
