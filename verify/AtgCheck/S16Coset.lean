import AtgCheck.S16FiniteBalls
import AtgCheck.S16ScaledIdeal

/-! Clearing finite denominators and undoing the scaling preserve
the radius product, with the product formula used at the actual places. -/
noncomputable section
namespace AtgCheck.Transfer
open NumberField Module Real OAI.NumberTheory.Transcendence
open NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped NumberField Classical nonZeroDivisors RealInnerProductSpace ComplexConjugate
variable {K : Type} [Field K] [NumberField K]
open Arith IsDedekindDomain

namespace FiniteBalls

variable (f : FiniteBalls K) {d : K} {s : Finset (FinPlace K)}
    {n : FinPlace K → ℕ} {c : FinPlace K → 𝓞 K}

def modulus (s : Finset (FinPlace K)) (n : FinPlace K → ℕ) : Ideal (𝓞 K) :=
  ∏ v ∈ s, v.asIdeal ^ n v

omit [NumberField K] in
theorem modulus_ne (s : Finset (FinPlace K)) (n : FinPlace K → ℕ) :
    modulus s n ≠ ⊥ := Finset.prod_ne_zero_iff.mpr (fun v _ => pow_ne_zero _ v.ne_bot)

def modulusUnit (s : Finset (FinPlace K)) (n : FinPlace K → ℕ) : (Frac K)ˣ :=
  Units.mk0 ((modulus s n) : Frac K) (FractionalIdeal.coeIdeal_ne_zero.mpr (modulus_ne _ _))

theorem product_modulus
    (hn : ∀ v, v.abv d * f.radius v = v.step ^ (-(n v:ℤ)))
    (s : Finset (FinPlace K)) :
    (FractionalIdeal.absNorm (modulusUnit s n).val:ℝ) *
      (∏ v ∈ s, (v.abv d * f.radius v)^v.deg) = 1 := by
  rw [modulusUnit,Units.val_mk0,FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast,
    modulus,map_prod,Nat.cast_prod,← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun v _ => by
    rw [map_pow,Nat.cast_pow,← v.step_pow_deg,hn,zpow_neg,zpow_natCast,
      inv_pow,pow_right_comm, mul_inv_cancel₀ (by have := v.step_pos; positivity)]

theorem recover_bound (hd : d ≠ 0)
    (hs : f.support ⊆ s) (ho : ∀ v ∉ s, v.abv d = 1)
    (hn : ∀ v, v.abv d * f.radius v = v.step ^ (-(n v:ℤ)))
    {r : InfinitePlace K → ℝ}
    (large : (finrank ℚ K:ℝ)^(finrank ℚ K) * (NumberField.discr K).natAbs ≤
       (∏ w, (r w)^w.mult) * ∏ v ∈ f.support, (f.radius v)^v.deg) :
    (finrank ℚ K:ℝ)^(finrank ℚ K) * (FractionalIdeal.absNorm (modulusUnit s n).val:ℝ) *
        (NumberField.discr K).natAbs ≤ ∏ w, (w d * r w)^w.mult := by
  have eq := f.product_modulus hn s
  simp_rw [mul_pow] at eq ⊢
  rw [Finset.prod_mul_distrib] at eq ⊢
  have norm := units hd s ho
  have hs' : ∏ v ∈ f.support, (f.radius v)^v.deg = ∏ v ∈ s, (f.radius v)^v.deg :=
    Finset.prod_subset hs (fun v _ hv => by rw [(f.standard v hv).2,one_pow])
  rw [hs'] at large
  have pos : 0 ≤ (FractionalIdeal.absNorm (modulusUnit s n).val:ℝ) :=
    Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _)
  have hpos : 0 < ∏ v ∈ s, v.abv d ^ v.deg :=
    Finset.prod_pos (fun v _ => pow_pos (v.abv.pos hd) _)
  apply (mul_le_mul_iff_of_pos_right hpos).mp
  calc
    _ = ((finrank ℚ K:ℝ)^(finrank ℚ K) * (NumberField.discr K).natAbs) *
        (FractionalIdeal.absNorm (modulusUnit s n).val:ℝ) * (∏ v ∈ s, v.abv d ^ v.deg) := by ring
    _ ≤ ((∏ w, (r w)^w.mult) * ∏ v ∈ s, (f.radius v)^v.deg) *
        (FractionalIdeal.absNorm (modulusUnit s n).val:ℝ) * (∏ v ∈ s, v.abv d ^ v.deg) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right large pos) hpos.le
    _ = (∏ w, (r w)^w.mult) * 1 := by rw [← eq];ring
    _ = _ := by rw [← norm];ring

theorem lift_bound {a : 𝓞 K} (hd : d ≠ 0) (hs : f.support ⊆ s)
    (hc : ∀ v, (c v : K) = d * f.center v)
    (hn : ∀ v, v.abv d * f.radius v = v.step ^ (-(n v:ℤ)))
    (ho : ∀ v ∉ s, v.abv d = 1)
    (ha : ∀ v ∈ s, a - c v ∈ v.asIdeal ^ n v)
    {y : K} (hy : y ∈ (modulusUnit s n : Set K)) (v : FinPlace K) :
    v.abv (((a:K)+y)/d - f.center v) ≤ f.radius v := by
  obtain ⟨z,hz,rfl⟩ := (FractionalIdeal.mem_coeIdeal _ (I:=modulus s n)).mp hy
  apply (mul_le_mul_iff_of_pos_left (v.abv.pos hd)).mp
  rw [← map_mul,mul_sub,mul_div_cancel₀ _ hd,← hc v,← RingOfIntegers.coe_eq_algebraMap z]
  have calc_eq : (a:K)+(z:K)-(c v:K) = ((a+z-c v : 𝓞 K) : K) := by simp
  rw [calc_eq]
  by_cases hv : v ∈ s
  · rw [hn,← v.mem_pow_iff]
    have j : modulus s n ≤ v.asIdeal ^ n v := Ideal.prod_le_inf.trans (Finset.inf_le hv)
    rw [add_sub_right_comm]
    exact Ideal.add_mem _ (ha v hv) (j hz)
  rw [ho v hv,(f.standard v (fun h => hv (hs h))).2,mul_one]
  exact v.abv_le_one _

theorem cover {r : InfinitePlace K → ℝ} (hr : ∀ v, 0 < r v)
    (large : (finrank ℚ K:ℝ)^(finrank ℚ K) * (NumberField.discr K).natAbs ≤
       (∏ w, (r w)^w.mult) * ∏ v ∈ f.support, (f.radius v)^v.deg)
    (x : mixedSpace K) :
    ∃ z : K, (∀ w, normAtPlace w (x - mixedEmbedding K z) ≤ r w) ∧
      (∀ v, v.abv (z-f.center v) ≤ f.radius v) := by
  obtain ⟨d,hd,c,n,hc,hn⟩ := f.clear
  obtain ⟨s,hs,ho⟩ := f.enlarge hd
  obtain ⟨a,ha⟩ := crt s c n
  obtain ⟨y,hy,h⟩ := translated_ideal (modulusUnit s n)
    (fun w => mul_pos (w.val.pos hd) (hr w)) (f.recover_bound hd hs ho hn large)
    (mixedEmbedding K d * x - mixedEmbedding K (a:K))
  refine ⟨((a:K)+y)/d,?_,f.lift_bound hd hs hc hn ho ha hy⟩
  intro w
  apply (mul_le_mul_iff_of_pos_left (w.val.pos hd)).mp
  have eq : mixedEmbedding K d * (x - mixedEmbedding K (((a:K)+y)/d)) =
      mixedEmbedding K d * x - mixedEmbedding K (a:K) - mixedEmbedding K y := by
    rw [mul_sub,← map_mul,mul_div_cancel₀ _ hd,map_add,sub_add_eq_sub_sub]
  have e := h w
  rw [← eq,map_mul,normAtPlace_apply] at e
  exact e

end FiniteBalls
end AtgCheck.Transfer
