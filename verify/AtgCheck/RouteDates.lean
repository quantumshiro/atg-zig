import AtgCheck.RouteSites

/-! Dates for two clusters, including either empty cluster.
A read precedes the letter by s⁻¹⁰. The entire paying slab around
the read stays outside the adjacent slabs and recording points. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open Radix Event AtgCheck.Circuit
variable {K A V : Type}
variable {m : ℕ} {f : Fin m → ℝ}

def margin (s : ℝ) := (s^9)⁻¹
def advance (s : ℝ) := (s^10)⁻¹
def sample (s x : ℝ) := x - advance s
def beginCut (s x : ℝ) := x - slab s/2
def endCut (s x : ℝ) := x + slab s/2

lemma hierarchy (hs : 3 ≤ s) :
    0 < slab s ∧ slab s ≤ advance s ∧ 3 * advance s ≤ margin s ∧
      margin s ≤ span s ∧ span s ≤ 1/12 := by
  have sp : 0 < s := by linarith
  have one : 1 ≤ s := by linarith
  refine ⟨positive_slab hs,?_,?_,?_,?_⟩
  · rw [advance,slab,inv_le_inv₀ (by positivity) (by positivity)]
    exact pow_le_pow_right₀ one (by decide)
  · unfold margin advance
    rw [mul_inv_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity),pow_succ s 9]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hs (pow_nonneg sp.le 9)
  · rw [margin,span,inv_le_inv₀ (by positivity) (by positivity)]
    exact pow_le_pow_right₀ one (by decide)
  rw [span,inv_le_iff_one_le_mul₀ (by positivity)]
  linarith only [pow_le_pow_left₀ (by norm_num) hs 3]

lemma between_reset {M : ℝ} (hM : 1 ≤ M) (hs : 3 ≤ s) (big : 1 ≤ fraction M * s) :
    slab s ≤ offset M := by
  have sp : 0 < s := by linarith
  have h : 0 < fraction M := (constants hM).2.2.2.1
  rw [slab,inv_le_iff_one_le_mul₀ (by positivity)]
  have rise : s ≤ s^11 := by
    simpa using pow_le_pow_right₀ (show 1 ≤ s by linarith) (show 1 ≤ (11:ℕ) by decide)
  have le : fraction M ≤ offset M := by unfold fraction at *; linarith
  exact big.trans (mul_le_mul le rise sp.le (h.le.trans le))

def lastIn (a : ℝ) (f : Fin m → ℝ) := if h : 0 < m then f ⟨m-1,by omega⟩ else a

structure Spaced (s a : ℝ) (f : Fin m → ℝ) : Prop where
  start : ∀ i, a + margin s ≤ f i
  finish : ∀ i, f i + margin s ≤ a + span s
  gaps : ∀ i j, i < j → f i + margin s ≤ f j

def evenly (m : ℕ) (s a : ℝ) (i : Fin m) := a + (i.val+1 : ℝ)*margin s

theorem enough (a : ℝ) (hs : 3 ≤ s) (count : (m:ℝ) ≤ s^5) :
    Spaced s a (evenly m s a) := by
  have sp : 0 ≤ margin s := by unfold margin;positivity
  constructor
  · intro i
    unfold evenly
    exact add_le_add le_rfl (le_mul_of_one_le_left sp (by simp))
  · intro i
    have e : (i.val:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast i.isLt
    have l := mul_le_mul_of_nonneg_right (e.trans count) sp
    have k : (s^5+1)*margin s < span s := room hs
    unfold evenly
    linarith
  intro i j h
  have e : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast h
  unfold evenly
  linarith only [mul_le_mul_of_nonneg_right e sp]

namespace Spaced

lemma interval (g : Spaced s a f) (hs : 3 ≤ s) (i : Fin m) :
    a ≤ f i ∧ f i ≤ a+span s := by
  obtain ⟨w,t,r,_,_⟩ := hierarchy hs
  constructor <;> linarith [g.start i,g.finish i]

lemma before_end (g : Spaced s a f) (hs : 3 ≤ s) (i : Fin m) : f i ≤ lastIn a f := by
  have il := i.isLt
  unfold lastIn
  rw [dif_pos (Nat.zero_lt_of_lt i.isLt)]
  rcases lt_or_eq_of_le (show i ≤ (⟨m-1,by omega⟩ : Fin m) by
    exact Fin.le_def.mpr (by change i.val ≤ m-1;omega)) with h|h
  · obtain ⟨w,t,r,_,_⟩ := hierarchy hs
    linarith [g.gaps _ _ h]
  exact le_of_eq (congrArg f h)

lemma bounds (g : Spaced s a f) (hs : 3 ≤ s) :
    a ≤ lastIn a f ∧ lastIn a f ≤ a+span s := by
  unfold lastIn
  split
  · exact g.interval hs _
  obtain ⟨w,t,r,j,_⟩ := hierarchy hs
  constructor <;> linarith

lemma in_range (g : Spaced s a f) (hs : 3 ≤ s) (i : Fin m) :
    a ≤ sample s (f i) ∧ sample s (f i) ≤ f i := by
  obtain ⟨w,t,r,_,_⟩ := hierarchy hs
  unfold sample
  constructor <;> linarith [g.start i]

lemma first_clear (g : Spaced s a f) (hs : 3 ≤ s) (i : Fin m) :
    endCut s a ≤ beginCut s (sample s (f i)) := by
  obtain ⟨w,t,r,_,_⟩ := hierarchy hs
  unfold endCut beginCut sample
  linarith [g.start i]

lemma separate (g : Spaced s a f) (hs : 3 ≤ s) {i j : Fin m} (h : i < j) :
    f i ≤ beginCut s (sample s (f j)) := by
  obtain ⟨w,t,r,_,_⟩ := hierarchy hs
  unfold beginCut sample
  linarith [g.gaps i j h]

end Spaced

lemma record_clear (hs : 3 ≤ s) : beginCut s (sample s x) + slab s ≤ x := by
  obtain ⟨w,t,_,_,_⟩ := hierarchy hs
  unfold beginCut sample
  linarith

lemma finish_clear (hs : 3 ≤ s) {P : Drawing} :
    P.last ≤ beginCut s (2/3-P.δ) := by
  obtain ⟨w,t,r,j,f⟩ := hierarchy hs
  unfold beginCut
  linarith only [w,t,r,j,f,P.endA,P.small]

end AtgCheck.Route
