import AtgCheck.IslandCutoff
import AtgCheck.StageDescentSize

/-! Compare both discrete cutoffs with the D used by the
descent. This estimate includes the forced minimum of one round. -/
noncomputable section
namespace AtgCheck.Islands
open Finset
open scoped Classical

open StageDescent.Series
variable {n A y m C : ℕ} {a : ℝ}

lemma bracket (ha : 0 ≤ a) (n : ℕ) :
    (2:ℝ)^⌊a*n⌋₊ ≤ hp a n ∧ hp a n ≤ 2^⌊a*n⌋₊ * 2 := by
  change _ ≤ (2:ℝ)^(a*(n:ℝ)) ∧ (2:ℝ)^(a*(n:ℝ)) ≤ _
  rw [← pow_succ,← Real.rpow_natCast,← Real.rpow_natCast]
  constructor
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by positivity))
  rw [Nat.cast_add,Nat.cast_one]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.lt_floor_add_one _).le

lemma approximate (ha : 0 ≤ a) (A n y : ℕ) :
    let p := (proxy y (e A n) ⌊a*n⌋₊:ℝ)
    p ≤ 2 * D A a n y ∧ D A a n y ≤ 2 * p := by
  let b := ⌊a*n⌋₊
  have ⟨l,u⟩ := bracket ha n
  have hi : ((y / 2^b : ℕ):ℝ) * 2^b ≤ y := by exact_mod_cast Nat.div_mul_le_self y (2^b)
  have lo : (y:ℝ) ≤ 2^b*((y / 2^b : ℕ)+1:ℝ) := by
    exact_mod_cast (Nat.lt_mul_div_succ y (by positivity : 0<2^b)).le
  have f : 0 < hp a n := hp_pos
  have ep : 1 ≤ (e A n:ℝ) := by exact_mod_cast (epos (A:=A) (n:=n))
  have above : ((y / 2^b : ℕ):ℝ) ≤ 2 * (y / hp a n) := by
    rw [← mul_div_assoc,le_div_iff₀ f]
    exact (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _)).trans (by linarith only [hi])
  have below : (y:ℝ) / hp a n ≤ ((y / 2^b : ℕ):ℝ)+1 := by
    rw [div_le_iff₀ f,mul_comm]
    exact lo.trans (mul_le_mul_of_nonneg_right l (by positivity))
  simp only [D,hp_neg,←div_eq_mul_inv,proxy,Nat.cast_add]
  change ((y / 2^b : ℕ):ℝ)+e A n ≤ _ ∧ _ ≤ 2*(((y / 2^b : ℕ):ℝ)+e A n)
  constructor <;> linarith only [ep,above,below,Nat.cast_nonneg (α:=ℝ) (y/2^b)]

def target (x z r : ℕ) := (x:ℝ)/2^depth x z r

theorem estimate (hm : 0<m) (hc : 0<C) (ha : 0 ≤ a)
    (hy : m ≤ y) (hx : e A n ≤ y) :
    let start := C*(per y m*m)
    let endSize := target start (e A n) ⌊a*n⌋₊
    D A a n y ≤ 8*endSize ∧ endSize ≤ 4*C*D A a n y := by
  let start := C*(per y m*m)
  let r := ⌊a*n⌋₊
  let b := depth start (e A n) r
  let z := proxy y (e A n) r
  have ⟨l,u⟩ := comparison hm epos hc hy hx r
  have small : (z:ℝ) ≤ 4 * target start (e A n) r := by
    rw [target,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast l
  have big : target start (e A n) r ≤ 2*C*(z:ℝ) := by
    rw [target,div_le_iff₀ (by positivity),mul_assoc (2*C:ℝ),mul_comm (z:ℝ)]
    exact_mod_cast u
  have ⟨p,q⟩ := approximate ha A n y
  refine ⟨q.trans ?_,big.trans ?_⟩
  · linarith only [small]
  refine (mul_le_mul_of_nonneg_left p (by positivity : 0≤2*(C:ℝ))).trans_eq ?_
  ring

end AtgCheck.Islands
