import AtgCheck.S16Envelope

/-! Explicit schedules in Lemma 16.2. The same exponent d+1 in
the fine radix works for every fixed power t. -/
noncomputable section
namespace AtgCheck.Transfer.Growth
open Filter
open scoped Classical Topology

variable {J : Scale} {f g u v : ℕ → ℝ}

def fine (d : ℕ) (j : ℕ) : ℕ := 2^(j^(d+1))
def precision (P : ℝ) := ⌊P^((10:ℝ)⁻¹)⌋₊
def cutoff (P : ℝ) := ⌈P^((20:ℝ)⁻¹)⌉₊

theorem root (h : Super J f) {k : ℕ} (hk : 0 < k) :
    Super J (fun i => (f i)^((k:ℝ)⁻¹)) := by
  intro d
  filter_upwards [h.dominates ((Poly.power J d).pow k),h.dominates (Poly.const J 0),J.large 0]
      with i hi hp hj
  rw [Real.le_rpow_inv_iff_of_pos (by positivity) hp (by positivity),Real.rpow_natCast]
  exact hi

theorem super_cutoff (h : Super J f) : Super J (fun i => (cutoff (f i):ℝ)) := by
  have high : Super J (fun i => (f i)^((20:ℝ)⁻¹)) := by simpa using root h (by decide : 0 < 20)
  exact high.mono (Eventually.of_forall fun _ => Nat.le_ceil _)

theorem super_precision (h : Super J f) : Super J (fun i => (precision (f i):ℝ)) := by
  have high : Super J (fun i => (f i)^((10:ℝ)⁻¹)) := by simpa using root h (by decide : 0 < 10)
  apply (high.sub (Poly.const J 1)).mono
  exact Eventually.of_forall fun i => (sub_le_iff_le_add).mpr (Nat.lt_floor_add_one _).le

theorem sparse (h : Super J f) :
    Tiny J (fun i => (cutoff (f i):ℝ) / precision (f i)) := by
  have p : Super J (fun i => (f i)^((20:ℝ)⁻¹)) := by simpa using root h (by decide : 0 < 20)
  apply (Tiny.ratio (Poly.const J 4) p).le
  filter_upwards [p.dominates (Poly.const J 2),h.dominates (Poly.const J 0),
      (super_precision h).dominates (Poly.const J 1)] with i hi hp hq
  have e : ((f i)^((20:ℝ)⁻¹))^2 = (f i)^((10:ℝ)⁻¹) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hp]
    congr 1
    norm_num
  let x := (f i)^((20:ℝ)⁻¹)
  have pos : 0 < x := by unfold x;linarith
  have c : (cutoff (f i):ℝ) ≤ x+1 := (Nat.ceil_lt_add_one pos.le).le
  have q : x^2 ≤ (precision (f i):ℝ)+1 := e.trans_le (Nat.lt_floor_add_one _).le
  constructor
  · positivity
  rw [div_le_div_iff₀ (by linarith : 0 < (precision (f i):ℝ)) pos]
  nlinarith [mul_le_mul_of_nonneg_right c pos.le]

theorem fine_magnitude (J : Scale) (d : ℕ) :
    Envelope J none (fun i => (fine d (J i):ℝ)) := by
  apply Envelope.ordinary (Poly.power J (d+1))
  filter_upwards with i
  rw [fine,Nat.cast_pow,Nat.cast_ofNat,abs_of_pos (by positivity),←Real.rpow_natCast,
    Nat.cast_pow]
  exact le_rfl

theorem fine_super (J : Scale) (d : ℕ) :
    Super J (fun i => (fine d (J i):ℝ) / amplifier J (some d) i) := by
  apply (Super.exp J).half.mono
  filter_upwards [J.tends.eventually (eventually_ge_atTop 2)] with i hi
  rw [fine,amplifier,Nat.cast_pow,Nat.cast_ofNat,div_le_div_iff₀ (by norm_num) (by positivity),←pow_add,←pow_succ]
  apply pow_le_pow_right₀ (by norm_num)
  rw [pow_succ]
  have le : 1 ≤ J i ^ d := one_le_pow₀ (by omega)
  nlinarith

theorem fine_large (d : ℕ) (p : Envelope J (some d) f) :
    ∀ᶠ i in atTop, f i ≤ 2^(fine d (J i)) := by
  obtain ⟨u,h,hu⟩ := p
  filter_upwards [(fine_super J d).dominates h,hu] with i hi hi'
  have pos := zero_lt_one.trans_le (one_amp J (some d) i)
  have k := (le_div_iff₀ pos).mp hi
  rw [←Real.rpow_natCast]
  exact (le_abs_self _).trans (hi'.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) k))

end AtgCheck.Transfer.Growth
