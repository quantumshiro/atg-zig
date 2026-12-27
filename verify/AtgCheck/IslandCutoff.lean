import AtgCheck.PacketBuilt

/-! The two stopping rules from Lemma 11.1. The integer proxy for
D uses floor division. A positive floor e absorbs the lost unit. -/
noncomputable section
namespace AtgCheck.Islands
open Finset
open scoped Classical

def depth (x e r : ℕ) := max 1 (min r (Nat.log 2 (x/e)))
def proxy (y e r : ℕ) := y / 2^r + e
def per (y m : ℕ) := (y+m-1)/m
variable {x y m e r C : ℕ}

lemma total (hm : 0<m) (hy : m ≤ y) :
    y ≤ per y m*m ∧ per y m*m ≤ 2*y := by
  unfold per
  have t := Nat.mod_add_div (y+m-1) m
  have l := Nat.mod_lt (y+m-1) hm
  rw [mul_comm]
  omega

theorem minimum (x e r : ℕ) : 1 ≤ depth x e r := le_max_left ..

lemma lower (he : 0<e) (hy : y ≤ x) (hx : e ≤ y) (r : ℕ) :
    2^depth x e r * proxy y e r ≤ 4*x := by
  rw [proxy,mul_add]
  have k := Nat.pow_le_pow_right (by decide : 0<2)
    (show depth x e r ≤ r+1 by unfold depth;omega)
  rw [pow_succ] at k
  have l := Nat.pow_le_pow_right (by decide : 0<2)
    (show depth x e r ≤ Nat.log 2 (x/e)+1 by unfold depth;omega)
  rw [pow_succ] at l
  have alt : 1 ≤ x/e := (Nat.le_div_iff_mul_le he).mpr (by simpa using hx.trans hy)
  have ku := Nat.mul_le_mul_right (y / 2^r) k
  have lu := Nat.mul_le_mul_right e l
  have z := (Nat.le_div_iff_mul_le he).mp (Nat.pow_log_le_self 2 (show x/e≠0 by omega))
  linarith only [ku,lu,Nat.mul_div_le y (2^r),hy,z]

lemma upper (he : 0<e) (hc : 0<C) (hy : x ≤ C*(2*y)) (r : ℕ) :
    x ≤ 2*C*(2^depth x e r * proxy y e r) := by
  by_cases h : r ≤ depth x e r
  · have step : y ≤ 2^r * proxy y e r := by
      have k := Nat.lt_mul_div_succ y (show 0 < 2^r by positivity)
      exact k.le.trans (Nat.mul_le_mul_left _ (by unfold proxy;omega))
    have top := step.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h))
    rw [mul_assoc, mul_left_comm]
    exact hy.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ top))
  have l : Nat.log 2 (x/e) ≤ depth x e r := by unfold depth at *;omega
  have up := (Nat.div_lt_iff_lt_mul he).mp (Nat.lt_pow_succ_log_self (by decide : 1<2) (x/e))
  rw [pow_succ] at up
  have q := Nat.pow_le_pow_right (by decide : 0<2) l
  have z : e ≤ proxy y e r := Nat.le_add_left ..
  calc
    x ≤ _ := up.le
    _ = 2*(2^Nat.log 2 (x/e)*e) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hc) (Nat.mul_le_mul q z)

theorem comparison (hm : 0<m) (he : 0<e) (hc : 0<C) (hy : m ≤ y) (hx : e ≤ y) (r : ℕ) :
    let start := C*(per y m*m)
    let part := 2^depth start e r * proxy y e r
    part ≤ 4*start ∧ start ≤ 2*C*part :=
  ⟨lower he ((total hm hy).1.trans (Nat.le_mul_of_pos_left _ hc)) hx r,
   upper he hc (Nat.mul_le_mul_left _ (total hm hy).2) r⟩

end AtgCheck.Islands
