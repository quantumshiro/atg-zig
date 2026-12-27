import AtgCheck.ZigDyadKernel
import AtgCheck.ZigRationalOrder
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.Ring

/-! Unique odd-coefficient normal forms for rational powers of two.
The abstract result records failure exactly when no representation of
the given rational number fits both machine fields. -/
namespace AtgCheck.Zig.Scalar.Dyad
variable {m n e k : ℤ} {p fuel : ℕ} {x y : Pair} {q r : ℚ}

def value (x : Pair) : ℚ := (x.1 : ℚ) * (2 : ℚ)^x.2
def Normal (x : Pair) : Prop := if x.1 = 0 then x.2 = 0 else Odd x.1
def FitsPair (x : Pair) : Prop := SignedFits 128 x.1 ∧ SignedFits 32 x.2
def Valid (x : Pair) : Prop := Normal x ∧ FitsPair x

def Exact (q : ℚ) : Prop := ∃ x, value x = q
def Representable (q : ℚ) : Prop := ∃ x, Valid x ∧ value x = q

noncomputable def result (q : ℚ) : Result Pair := by
  classical
  exact if h : Representable q then .ok h.choose else .error (.err .overflow)

lemma Normal.zero (h : Normal x) (hz : x.1 = 0) : x.2 = 0 := by
  simpa [Normal,hz] using h

lemma Normal.odd (h : Normal x) (hz : x.1 ≠ 0) : Odd x.1 := by
  simpa [Normal,hz] using h

lemma of_odd (h : Odd m) (e : ℤ) : Normal (m,e) := by
  have hm : m ≠ 0 := by rw [Int.odd_iff] at h; omega
  simpa [Normal,hm] using h

lemma Normal.safe (h : Normal x) (hx : SignedFits 128 x.1) : Safe 128 x.1 := by
  by_cases hz : x.1 = 0
  · rw [hz,Safe]; decide
  have odd := Int.odd_iff.mp (h.odd hz)
  unfold SignedFits at hx
  unfold Safe
  omega

lemma Valid.safe (h : Valid x) : Safe 128 x.1 := h.1.safe h.2.1
lemma zero_valid : Valid (0,0) := by
  exact ⟨by simp [Normal],by unfold FitsPair SignedFits; decide⟩

lemma value_zero (e : ℤ) : value (0,e) = 0 := by simp [value]

lemma value_eq_zero : value x = 0 ↔ x.1 = 0 := by
  simp [value,zpow_ne_zero _ (show (2:ℚ) ≠ 0 by decide)]

lemma value_eq (e : ℤ) : value (m,e) = value (n,e) ↔ m = n := by
  simp only [value,mul_left_inj' (zpow_ne_zero e (show (2:ℚ) ≠ 0 by decide)),
    Int.cast_inj]

lemma value_scale (m : ℤ) (h : k ≤ e) :
    value (m * 2^(e-k).toNat, k) = value (m,e) := by
  simp only [value,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,mul_assoc,
    ← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr h), ← zpow_add₀ (by decide : (2:ℚ) ≠ 0),
    sub_add_cancel]

lemma odd_exp_le (hm : Odd m) (h : value (m,e) = value (n,k)) : k ≤ e := by
  by_contra! ht
  rw [← value_scale n ht.le,value_eq] at h
  have ev : Even (n * 2^(k-e).toNat) := by
    rw [even_iff_two_dvd]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  exact Int.not_even_iff_odd.mpr hm (h.symm ▸ ev)

theorem unique (hx : Normal x) (hy : Normal y) : value x = value y ↔ x = y := by
  refine ⟨fun h => ?_,fun h => congrArg value h⟩
  have z : x.1 = 0 ↔ y.1 = 0 := by rw [← value_eq_zero,h,value_eq_zero]
  by_cases hz : x.1 = 0
  · exact Prod.ext (hz.trans (z.mp hz).symm) ((hx.zero hz).trans (hy.zero (z.mp hz)).symm)
  have he : x.2 = y.2 :=
    le_antisymm (odd_exp_le (hy.odd (z.not.mp hz)) h.symm) (odd_exp_le (hx.odd hz) h)
  refine Prod.ext ?_ he
  apply (value_eq y.2).mp
  change value (x.1,x.2) = value (y.1,y.2) at h
  rwa [he] at h

theorem success : result q = .ok x ↔ Valid x ∧ value x = q := by
  classical
  rw [result]
  split
  · rename_i h
    have hs := h.choose_spec
    rw [Except.ok.injEq]
    exact ⟨fun e => e ▸ hs,fun hx => (unique hs.1.1 hx.1.1).mp (hs.2.trans hx.2.symm)⟩
  · rename_i h
    exact iff_of_false (by nofun) (fun hx => h ⟨_,hx⟩)

theorem failure : result q = .error (.err .overflow) ↔ ¬ Representable q := by
  classical
  rw [result]
  split <;> simp_all

theorem too_large (h : Normal x) (hf : ¬FitsPair x) :
    result (value x) = .error (.err .overflow) := by
  apply failure.mpr
  rintro ⟨y,hy,hv⟩
  exact hf ((unique hy.1 h).mp hv ▸ hy.2)

theorem stored (h : Valid x) : result (value x) = .ok x := success.mpr ⟨h,rfl⟩

theorem zero : result 0 = .ok (0,0) := success.mpr ⟨zero_valid,value_zero 0⟩

end AtgCheck.Zig.Scalar.Dyad
