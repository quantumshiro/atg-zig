import AtgCheck.S16Monic
import Mathlib.Analysis.Polynomial.CauchyBound

/-! The roots of a monic chart are uniformly bounded over the
closed base polydisc. No continuity of enumerations of roots is needed. -/
noncomputable section
namespace AtgCheck.Transfer.Chart
open OAI.NumberTheory.Transcendence Arith Multiplier Interpolation Finset Module NumberField
open scoped Classical NumberField
variable {K₀ K F I : Type} [Field K₀] [Field K] [Field F]
variable {n m b h W D t l : ℕ}

open Polynomial
open scoped NNReal
namespace MonicChart

variable (C : MonicChart K₀ n m b) (σ : K₀ →+* ℂ)


theorem monic_at (a : Domain n) : (C.specialized σ a).Monic := C.monic.map _

theorem degree_at (a : Domain n) : (C.specialized σ a).natDegree = b+1 :=
  (C.monic.natDegree_map _).trans C.degree

theorem branches (a : Domain n) (good : (C.specialized σ a).Separable) :
    ∃ f : Nodes b → ℂ, Function.Injective f ∧ ∀ i, (C.specialized σ a).eval (f i) = 0 := by
  let q := C.specialized σ a
  have size : Fintype.card (↥q.roots.toFinset) = b+1 := by
    rw [Fintype.card_coe,Multiset.toFinset_card_of_nodup (nodup_roots good),
      ←(IsAlgClosed.splits _).natDegree_eq_card_roots,C.degree_at]
  let e := (Fintype.equivFinOfCardEq size).symm
  refine ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,?_⟩
  intro i
  exact (mem_roots (C.monic_at σ a).ne_zero).mp (Multiset.mem_toFinset.mp (e i).property)

lemma compact (p : Polydisc n) : IsCompact {a | p.contains a} :=
  isCompact_pi_infinite (fun i => isCompact_closedBall (p.c i) (p.r i))

lemma continuous_entry (f : MvPolynomial (Fin n) K₀) :
    Continuous (fun a : Domain n => baseMap σ a f) := by
  change Continuous (fun a : Domain n => MvPolynomial.eval₂ σ a f)
  simp only [MvPolynomial.eval₂_eq]
  fun_prop

lemma continuous_value (q : Polynomial (MvPolynomial (Fin n) K₀)) :
    Continuous (fun x : Domain n × ℂ => q.eval₂ (baseMap σ x.1) x.2) := by
  simp only [eval₂_eq_sum_range]
  exact continuous_finsetSum _ (fun i _ =>
    ((continuous_entry σ _).comp continuous_fst).mul (continuous_snd.pow _))

lemma continuous_root :
    Continuous (fun x : Domain n × ℂ => (C.specialized σ x.1).eval x.2) := by
  simp only [specialized,eval_map]
  exact continuous_value σ C.equation

theorem bounded_roots (p : Polydisc n) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ a, p.contains a → ∀ z : ℂ, (C.specialized σ a).eval z = 0 → ‖z‖ ≤ R := by
  choose f hf using fun i : Fin (b+1) => (compact p).exists_bound_of_continuousOn
    (continuous_entry σ (C.equation.coeff i.val)).continuousOn
  obtain ⟨R,hR⟩ := (Set.finite_range f).exists_le
  let A := Real.toNNReal R
  refine ⟨↑(A+1),by positivity,?_⟩
  intro a ha z hz
  have h (i : ℕ) (hi : i ∈ range (C.specialized σ a).natDegree) :
      ‖(C.specialized σ a).coeff i‖₊ ≤ A := by
    rw [C.degree_at,mem_range] at hi
    rw [specialized,coeff_map]
    exact (show ‖baseMap σ a (C.equation.coeff i)‖ ≤ (A:ℝ) from
      (hf ⟨i,hi⟩ a ha).trans ((hR _ ⟨⟨i,hi⟩,rfl⟩).trans (Real.le_coe_toNNReal _)))
  have e := IsRoot.norm_lt_cauchyBound (C.monic_at σ a).ne_zero hz
  rw [cauchyBound,(C.monic_at σ a).leadingCoeff,nnnorm_one,div_one] at e
  exact NNReal.coe_le_coe.mpr (e.le.trans (add_le_add_left (Finset.sup_le h) _))

end MonicChart
end AtgCheck.Transfer.Chart
