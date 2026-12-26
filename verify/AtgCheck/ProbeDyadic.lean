import AtgCheck.ProbeSequence

/-! Dyadic choices of all structural constants. The only asymptotic inequality used for the probe charge is W⁴(2^{1−p₀})^W → 0. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

namespace Dyadic
variable {W : ℕ} {p : ℝ} {P : Params}

def step (W : ℕ) := (1/2:ℝ)^W
def stages (W : ℕ) := 18*(2^W-1)+1
def length (k W : ℕ) := 32*k*4^W
def rate (p : ℝ) := (1/2:ℝ)^(p-1)

instance neStages : NeZero (stages W) := ⟨by unfold stages;omega⟩
instance neLength [NeZero k] : NeZero (length k W) :=
  ⟨by unfold length; have := NeZero.pos k;positivity⟩

lemma step_pos (W : ℕ) : 0 < step W := pow_pos (by norm_num) _
lemma step_le (W : ℕ) : step W ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

lemma step_eq (W : ℕ) : step W = 1/(2:ℝ)^W := by rw [step,div_pow,one_pow]

lemma fee_eq (W : ℕ) (p : ℝ) : (step W)^p = step W * (rate p)^W := by
  rw [rate,← Real.rpow_mul_natCast (by norm_num),mul_comm (p-1),
    Real.rpow_natCast_mul (by norm_num),← step,Real.rpow_sub (step_pos _),Real.rpow_one]
  field_simp [ne_of_gt (step_pos W)]

lemma stages_price (W : ℕ) : (stages W : ℝ)*step W ≤ 18 := by
  have h : 1 ≤ 2^W := Nat.one_le_pow _ _ (by decide)
  rw [step_eq,stages,Nat.cast_add,Nat.cast_mul,Nat.cast_sub h,Nat.cast_pow]
  push_cast
  field_simp
  linarith

lemma length_eq (k W : ℕ) : (length k W : ℝ)*(step W)^2 = 32*k := by
  simp only [length,step_eq,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,div_pow,one_pow]
  rw [← pow_mul,mul_comm W 2,pow_mul]
  norm_num

lemma length_ceil (k W : ℕ) :
    ⌈32*k/(step W)^2⌉₊ = length k W := by
  rw [← length_eq k W,mul_div_cancel_right₀ _ (pow_ne_zero _ (step_pos W).ne'),
    Nat.ceil_natCast]

structure Large (k W : ℕ) (p : ℝ) : Prop where
  many : 10+2*k ≤ (W:ℝ)
  short : 74*step W ≤ 1
  cheap : 1152*k*((W:ℝ)^4*(rate p)^W) ≤ 1

theorem eventually_large (k : ℕ) (h : 1 < p) : ∀ᶠ W in atTop, Large k W p := by
  have n : 0 ≤ rate p := Real.rpow_nonneg (by norm_num) _
  have u : rate p < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr h)
  have a : Tendsto (fun W => 74*step W) atTop (𝓝 0) := by
    simpa [step] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul 74
  have b : Tendsto (fun W : ℕ => 1152*k*((W:ℝ)^4*(rate p)^W)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 4 n u).const_mul (1152*k:ℝ)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (10+2*k:ℝ),
    a.eventually_le_const zero_lt_one,b.eventually_le_const zero_lt_one] with W x y z
  exact ⟨x,y,z⟩

lemma Large.positive (h : Large k W p) : 0 < W :=
  Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le (by positivity) h.many)

end Dyadic

end AtgCheck.Probe
