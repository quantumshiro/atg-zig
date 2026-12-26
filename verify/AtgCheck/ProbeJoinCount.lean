import AtgCheck.ProbeMatching
import AtgCheck.CompactCount

/-! Finite counting of sampler tables. We first cap the outdegree and then prune the high-indegree targets. This version permits repeated edges. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

namespace Joins
open AtgCheck.Compact
variable {m b r a D : ℕ}

def cutoff (m b : ℕ) := ⌈(m:ℝ)/b⌉₊

lemma cutoff_le (pos : 0 < b) : cutoff m b ≤ a ↔ m ≤ b*a := by
  rw [cutoff,Nat.ceil_le,div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast Iff.rfl

lemma estimate_failure (pos : 0 < b) (hm : 0 < m)
    (small : (1-1/(b:ℝ))^r < 1/4) :
    budget m m (r*b) (cutoff m b) (m-cutoff m b) < 1 := by
  let a := cutoff m b
  have n := (cutoff_le (m:=m) (a:=a) pos).mp le_rfl
  have l : a ≤ m := (cutoff_le pos).mpr (Nat.le_mul_of_pos_left _ pos)
  have size (i : ℕ) : (m.choose i : ℝ) ≤ (2:ℝ)^m := by
    exact_mod_cast Nat.choose_le_two_pow m i
  have nn : 0 ≤ 1-1/(b:ℝ) := sub_nonneg.mpr
    ((div_le_one (by positivity)).mpr (by exact_mod_cast pos))
  have upper : 1-1/(b:ℝ) ≤ 1 := sub_le_self _ (by positivity)
  have base : ((m-a:ℕ):ℝ)/m ≤ 1-1/(b:ℝ) := by
    rw [Nat.cast_sub l]
    field_simp
    nlinarith [show (m:ℝ) ≤ b*a by exact_mod_cast n]
  have exp : r*m ≤ r*b*a := by rw [mul_assoc];exact Nat.mul_le_mul_left _ n
  have c := (pow_le_pow_left₀ (by positivity) base (r*b*a)).trans
    (pow_le_pow_of_le_one nn upper exp)
  have z : (2:ℝ)^m * 2^m * (1-1/(b:ℝ))^(r*m) < 1 := by
    rw [pow_mul,← mul_pow,← mul_pow]
    have x : 2*2*(1-1/(b:ℝ))^r < 1 := by linarith
    simpa using pow_lt_pow_left₀ x (by positivity) hm.ne'
  exact lt_of_le_of_lt (mul_le_mul
    (mul_le_mul (size a) (size (m-a)) (by positivity) (by positivity)) c
      (by positivity) (by positivity)) z

lemma ample (b : ℕ) (pos : 0 < b) : ∃ r, 0 < r ∧ (1-1/(b:ℝ))^(r:ℕ) < 1/4 := by
  have nn : 0 ≤ 1-1/(b:ℝ) := sub_nonneg.mpr
    ((div_le_one (by positivity)).mpr (by exact_mod_cast pos))
  have u : 1-1/(b:ℝ) < 1 := sub_lt_self _ (by positivity)
  exact ((eventually_gt_atTop 0).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one nn u).eventually_lt_const
      (by norm_num : (0:ℝ)<1/4))).exists

lemma raw (pos : 0 < b) (hm : 0 < m)
    (small : (1-1/(b:ℝ))^r < 1/4) :
    ∃ f : Table m m (r*b), ∀ s t : Finset (Fin m), m ≤ b*s.card → m ≤ b*t.card →
      ∃ x ∈ s, ∃ i, f x i ∈ t := by
  let U := Table m m (r*b)
  have hn : 0 < (Fintype.card U:ℝ) := by simp only [U,Table,Fintype.card_fun,Fintype.card_fin];positivity
  let a := cutoff m b
  have h := (AtgCheck.Compact.estimate hm m (r*b) a (m-a)).trans_lt
    (mul_lt_of_lt_one_left hn (estimate_failure pos hm small))
  have l : (events m m (r*b) a (m-a)).card < (univ : Finset U).card := by
    rw [card_univ]
    exact_mod_cast h
  obtain ⟨f,_,clean⟩ := exists_mem_notMem_of_card_lt_card l
  refine ⟨f,?_⟩
  intro s t large wide
  obtain ⟨w,u,c⟩ := exists_subset_card_eq ((cutoff_le pos).mpr large)
  by_contra! bad
  have incl : nb f w ⊆ tᶜ := by
    intro y hy
    obtain ⟨x,hx,z⟩ := mem_biUnion.mp hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp z
    exact mem_compl.mpr (bad x (u hx) i)
  have bnd := card_le_card incl
  rw [card_compl,Fintype.card_fin] at bnd
  exact (avoid clean (by omega) w c).not_ge
    (bnd.trans (Nat.sub_le_sub_left ((cutoff_le pos).mpr wide) _))

end Joins

end AtgCheck.Probe
