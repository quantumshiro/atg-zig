import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Lattice
import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Tint

/-!
## Short tests and two errors on a finite dictionary

We use OpenAI's transference and lattice lemmas to allow an arbitrary
rational target, with no dependence on the number of vectors. The reverse
implication uses integrality of the target and bounds its growth.
-/
namespace AtgCheck.Comparison
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Schanuel TensorPrice
open Filter
open scoped Classical

variable {X I : Type} [Fintype X] [Fintype I] {w : I → X → ℚ} {g : X → ℚ}
  {p q k h d r : ℕ}

lemma short_iff {a : ℚ} : ShortEntry h a ↔ Coeff h a := by
  refine ⟨fun hs => ?_, Stamp.tiny⟩
  obtain ⟨hi, hb⟩ := hs inferInstance
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have eq : (z : ℚ) = a := by simpa using hz
  clear hz
  subst a
  have bound := hb (Rat.castHom ℂ)
  rw [map_intCast, Complex.norm_intCast, Real.rpow_natCast] at bound
  exact ⟨⟨z, rfl⟩, by exact_mod_cast bound⟩

/-- Dyadics with a common denominator of at most H bits and magnitude ≤ 2^H. -/
def Approx (k H : ℕ) (w : I → X → ℚ) (g : X → ℚ) : Prop :=
  ∃ d : ℕ, d ≤ H ∧ ∃ a : I → ℚ, (∀ i, Coeff (d + H) (a i)) ∧
    ∀ x, Near k (g x) (∑ i, a i / 2^d * w i x)

/-- Quantitative bridge from a short dual test to the two errors.
The denominator exponent d may be enlarged arbitrarily. -/
theorem of_test (hx : Fintype.card X ≤ 2^p) (hw : ∀ i x, Coeff q (w i x))
    (hd : 3*p + q + 1 + k ≤ d) (ht : Stamp.Test (d + k) w g) :
    Approx k d w g := by
  let t : X → ℝ := (2 ^ d : ℝ) • (fun x => (g x : ℝ))
  let := Arith.TransferLaws.assemblyStep
  obtain ⟨z, hz, err⟩ := Arith.TransferLaws.real (Stamp.Lattice.lattice (d + k) w) t
    ((2 ^ (p + q + 1))⁻¹) (by positivity) (by
      intro y hy hyz
      exact ⟨0, by unfold t; rw [dotProduct_smul, Stamp.Lattice.dual hx hw ht y hy hyz]; norm_num⟩)
  obtain ⟨a, b, ha, ez⟩ := Stamp.Lattice.reduce hw hz
  refine ⟨d, le_rfl, a, fun i => (ha i).mono (by omega), fun x => ⟨b x, ?_⟩⟩
  have dist : |2^d * g x - ((∑ i, a i * w i x) + 2^(d+k) * b x)| ≤
      (2 : ℚ)^(3*p + q + 1) := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_abs, Rat.cast_sub, Rat.cast_mul, ← ez, Rat.cast_pow, Rat.cast_ofNat,
      Rat.cast_pow, Rat.cast_ofNat]
    change |(t - z) x| ≤ _
    rw [← Real.norm_eq_abs]
    refine (norm_le_pi_norm ..).trans ?_
    rw [norm_sub_rev]
    refine err.trans ?_
    rw [div_inv_eq_mul, show 3*p+q+1 = p*2+(p+q+1) by omega, pow_add _ (p*2), pow_mul]
    gcongr
    exact_mod_cast hx
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < 2^d)
  rw [← abs_of_pos (by positivity : (0:ℚ) < 2^d), ← abs_mul, abs_of_pos (by positivity : (0:ℚ) < 2^d)]
  rw [mul_sub, mul_sub, Finset.mul_sum]
  have eq (i : I) : 2^d * (a i / 2^d * w i x) = a i * w i x := by
    rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)]
  simp_rw [eq]
  rw [← mul_assoc, ← pow_add, sub_sub]
  refine dist.trans ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)]
  apply pow2_zmono
  omega

private lemma integral_near_zero {z : ℚ} (hz : Coeff h z) (hn : Near (h+1) z 0) :
    z = 0 := by
  obtain ⟨t, rfl⟩ := hz.whole
  obtain ⟨a, ha⟩ := hn
  have lt : |(t : ℚ) - 2^(h+1) * a| < 1 := by
    rw [sub_zero] at ha
    exact ha.trans_lt (zpow_lt_one_of_neg₀ (by norm_num) (by omega))
  have small : |t - 2^(h+1) * a| < 1 := by exact_mod_cast lt
  have eq : t = 2^(h+1) * a := by rw [abs_lt] at small; omega
  have bound : |t| ≤ 2^h := by exact_mod_cast hz.bound
  by_cases h0 : a = 0
  · simp [eq, h0]
  rw [eq, abs_mul, abs_of_pos (by positivity : (0:ℤ) < 2^(h+1))] at bound
  have := le_mul_of_one_le_right (show (0:ℤ) ≤ 2^(h+1) by positivity) (Int.one_le_abs h0)
  exact False.elim ((pow_lt_pow_right₀ (by norm_num : (1:ℤ) < 2)
    (Nat.lt_succ_self h)).not_ge (this.trans bound))

/-- A sufficiently accurate rational linear combination passes every short
dual test. The tested vectors themselves need no entry bound here. -/
theorem test_of_near (hx : Fintype.card X ≤ 2^p) (hg : ∀ x, Coeff r (g x))
    (hk : 2*(p+h)+r+1 ≤ k) {a : I → ℚ}
    (hn : ∀ x, Near k (g x) (∑ i, a i * w i x)) : Stamp.Test h w g := by
  intro f hf kill
  have card : Nat.clog 2 (Nat.card X) ≤ p := by
    rw [Nat.card_eq_fintype_card]
    exact (Nat.clog_le_iff_le_pow (by decide)).mpr hx
  have vanish : (∑ x, f x * ∑ i, a i * w i x) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    simp_rw [mul_left_comm (f _) (a i)]
    rw [← Finset.mul_sum, show (∑ x, f x * w i x) = 0 from kill i, mul_zero]
  apply integral_near_zero (h := p + h + r)
  · exact Coeff.sum (fun x => (hf x).mul (hg x)) (by omega)
  rw [← vanish]
  exact Near.sum (m := p+h+r+1+p) (fun x => (hn x).mul_coeff (hf x) (by omega)) (by omega)

theorem test_of_approx (hx : Fintype.card X ≤ 2^p) (hg : ∀ x, Coeff r (g x))
    (hk : 2*(p+h)+r+1 ≤ k) (ha : Approx k d w g) : Stamp.Test h w g := by
  obtain ⟨l, _, a, _, hn⟩ := ha
  exact test_of_near hx hg hk (a := fun i => a i / 2^l) hn

/-- This is precisely the short-vector clause of OpenAI's Tests over ℚ. -/
theorem tests_iff {S : Type} (A : Set (Obj ℚ S)) (b : ℝ) (L : Tensor.Layout S X) :
    Tests A h b L g ↔ ∃ W : Finset (X → ℚ), (W.card : ℝ) ≤ 2^b ∧
      (∀ w ∈ W, (Raw.of L w).obj ∈ A) ∧ Stamp.Test h (fun i : W => i.val) g := by
  unfold Tests
  refine exists_congr fun W => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · exact fun ht f hf kill => ht f (fun x => short_iff.mpr (hf x)) (fun w hw => kill ⟨w,hw⟩)
  · exact fun ht f hf kill => ht f (fun x => short_iff.mp (hf x)) (fun w => kill w.val w.property)

section Family
variable {Y J : ℕ → Type} [∀ n, Fintype (Y n)] {T : (n : ℕ) → J n → Type}
  [∀ n j, Fintype (T n j)]

/-- Each j selects one admissible list of vectors. For example j may record
a copy budget and a palette of allowed local maps. Both sides use the very
same lists. In particular this equivalence introduces no extra copies. -/
theorem uniform_iff (v : ∀ n j, T n j → Y n → ℚ) (t : ∀ n, Y n → ℚ)
    (hx : ∀ n, Fintype.card (Y n) ≤ 2^(p*n))
    (hg : ∀ n x, Coeff (r*n) (t n x))
    (hw : ∀ n j i x, Coeff (q*n) (v n j i x)) :
    (∀ c : ℕ, ∀ᶠ n in atTop, ∃ j, Stamp.Test (c*n) (v n j) (t n)) ↔
    (∀ c : ℕ, ∃ H : ℕ, ∀ᶠ n in atTop, ∃ j, Approx (c*n) (H*n) (v n j) (t n)) := by
  constructor
  · intro all c
    let H := 3*p + q + 1 + c
    refine ⟨H, ?_⟩
    filter_upwards [all (H + c), eventually_ge_atTop 1] with n ht hn
    obtain ⟨j, hj⟩ := ht
    rw [add_mul] at hj
    refine ⟨j, of_test (hx n) (hw n j) ?_ hj⟩
    simp only [H, add_mul, one_mul, mul_assoc]
    omega
  · intro all c
    obtain ⟨H, hH⟩ := all (2*(p+c)+r+1)
    filter_upwards [hH, eventually_ge_atTop 1] with n ht hn
    obtain ⟨j, hj⟩ := ht
    refine ⟨j, test_of_approx (hx n) (hg n) ?_ hj⟩
    simp only [add_mul, one_mul, mul_assoc, mul_add]
    omega

end Family
end AtgCheck.Comparison
