import OAI.NumberTheory.Transcendence.Arith.Place.Product
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! A single representative and a single integral ideal encode all the
finite balls after multiplication by a common denominator. -/
noncomputable section
namespace AtgCheck.Transfer
open NumberField Module Real OAI.NumberTheory.Transcendence
open NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped NumberField Classical nonZeroDivisors RealInnerProductSpace ComplexConjugate
variable {K : Type} [Field K] [NumberField K]
open Arith IsDedekindDomain


structure FiniteBalls (K : Type) [Field K] [NumberField K] where
  support : Finset (FinPlace K)
  center : FinPlace K → K
  radius : FinPlace K → ℝ
  positive : ∀ v, 0 < radius v
  value : ∀ v, ∃ x : K, v.abv x = radius v
  standard : ∀ v ∉ support, center v = 0 ∧ radius v = 1

namespace FiniteBalls
variable (f : FiniteBalls K)

theorem clear :
    ∃ d : K, d ≠ 0 ∧ ∃ (c : FinPlace K → 𝓞 K) (n : FinPlace K → ℕ),
      (∀ v, (c v : K) = d * f.center v) ∧
      (∀ v, v.abv d * f.radius v = v.step ^ (-(n v:ℤ))) := by
  choose u hu using f.value
  let s := (f.support.image f.center) ∪ f.support.image u
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finset (𝓞 K)⁰ s
  let d : K := b.val
  have ne : d ≠ 0 := by
    change algebraMap (𝓞 K) K b.val ≠ 0
    exact (map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr (nonZeroDivisors.coe_ne_zero b)
  have cm (v) : ∃ c : 𝓞 K, (c:K) = d * f.center v := by
    by_cases hv : v ∈ f.support
    · obtain ⟨c,hc⟩ := hb _ (Finset.mem_union_left _ (Finset.mem_image_of_mem f.center hv))
      exact ⟨c,by rw [Algebra.smul_def] at hc;exact hc⟩
    exact ⟨0,by simp [(f.standard v hv).1]⟩
  have levels (v : FinPlace K) : ∃ n : ℕ, v.abv d * f.radius v = v.step ^ (-(n:ℤ)) := by
    have small : v.abv d * f.radius v ≤ 1 := by
      by_cases hv : v ∈ f.support
      · obtain ⟨a,ha⟩ := hb _ (Finset.mem_union_right _ (Finset.mem_image_of_mem u hv))
        rw [← hu v,← map_mul,show d*u v = (a:K) from by rw [Algebra.smul_def] at ha;exact ha.symm]
        exact v.abv_le_one a
      rw [(f.standard v hv).2,mul_one]
      exact v.abv_le_one b.val
    have eu : u v ≠ 0 := by
      intro h
      exact (f.positive v).ne' (by rw [← hu v,h,map_zero])
    let e := WithZero.log (v.valuation K (d*u v))
    have he : v.abv d * f.radius v = v.step ^ e := by
      rw [← hu v,← map_mul]
      exact v.abv_eq_step (mul_ne_zero ne eu)
    have hle := (zpow_le_one_iff_right₀ v.one_lt_step).mp (he ▸ small : v.step ^ e ≤ 1)
    exact ⟨(-e).toNat,by rw [Int.toNat_of_nonneg (by omega),neg_neg]; exact he⟩
  choose c hc using cm
  choose n hn using levels
  exact ⟨d,ne,c,n,hc,hn⟩

theorem enlarge {d : K} (hd : d ≠ 0) :
    ∃ s : Finset (FinPlace K), f.support ⊆ s ∧ ∀ v ∉ s, v.abv d = 1 := by
  have hs := (Place.hasFiniteMulSupport hd).preimage
    (Place.fin_injective (K := K)).injOn
  refine ⟨f.support ∪ hs.toFinset,Finset.subset_union_left,?_⟩
  intro v hv
  by_contra ne
  exact hv (Finset.mem_union_right _ (hs.mem_toFinset.mpr ne))

theorem crt (s : Finset (FinPlace K)) (c : FinPlace K → 𝓞 K) (n : FinPlace K → ℕ) :
    ∃ a : 𝓞 K, ∀ v ∈ s, a - c v ∈ v.asIdeal ^ n v := by
  let J (i : s) := i.val.asIdeal ^ n i.val
  have cop : Pairwise (Function.onFun IsCoprime J) := by
    intro i j ne
    have neq : i.val.asIdeal ≠ j.val.asIdeal := fun he => ne (Subtype.ext (HeightOneSpectrum.ext he))
    exact (Ideal.isCoprime_of_isMaximal neq).pow
  obtain ⟨a,ha⟩ := Ideal.quotientInfToPiQuotient_surj cop (fun i => Ideal.Quotient.mk (J i) (c i))
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨y,fun v hv => Ideal.Quotient.eq.mp ?_⟩
  exact congrFun ha ⟨v,hv⟩

theorem units {d : K} (hd : d ≠ 0) (s : Finset (FinPlace K)) (hs : ∀ v ∉ s, v.abv d = 1) :
    (∏ w : InfinitePlace K, w d ^ w.mult) * (∏ v ∈ s, v.abv d ^ v.deg) = 1 := by
  have hf : Function.HasFiniteMulSupport (fun v : Place K => v.abv d ^ v.deg) :=
    (Place.hasFiniteMulSupport hd).subset (fun v hv he => hv (by
      change v.abv d ^ _ = 1
      rw [show v.abv d = 1 from he,one_pow]))
  have prod := Place.finprod_abv_pow_deg hd
  rw [Place.finprod_split hf] at prod
  simp only [Place.abv_fin,Place.deg_fin,Place.abv_inf,Place.deg_inf] at prod
  rwa [finprod_eq_prod_of_mulSupport_subset (s:=s) _ (by
    intro v hv
    by_contra he
    exact hv (by change v.abv d ^ _ = 1; rw [hs v he,one_pow]))] at prod

end FiniteBalls
end AtgCheck.Transfer
