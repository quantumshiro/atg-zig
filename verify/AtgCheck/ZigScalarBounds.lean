import AtgCheck.ZigScalarEval
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.NormNum

/-! Width facts shared by exact scalar kernels. Symmetric bounds
exclude the most-negative value so that sign reversal is safe. The
input type itself still admits that value. -/
namespace AtgCheck.Zig.Scalar

def Safe (bits : ℕ) (x : ℤ) : Prop := x.natAbs < 2^(bits-1)

variable {p a b : ℕ} {w : Width} {x y z v : ℤ}

theorem checked (h : SignedFits (w.bits p) x) (e : Stop := .trap .overflow) :
    signed p w x e = .ok x := if_pos h

theorem magnitude (h : SignedFits a x) : x.natAbs ≤ 2^(a-1) := by
  have e : (2:ℤ)^(a-1) = ((2^(a-1) : ℕ) : ℤ) := by simp
  unfold SignedFits at h
  rw [e] at h
  omega

theorem Safe.fits (h : Safe a x) : SignedFits a x := by
  have e : (2:ℤ)^(a-1) = ((2^(a-1) : ℕ) : ℤ) := by simp
  unfold SignedFits
  unfold Safe at h
  rw [e]
  omega

theorem Safe.neg (h : Safe a x) : Safe a (-x) := by simpa [Safe] using h

theorem Safe.tdiv (h : Safe a x) (d : ℤ) : Safe a (x.tdiv d) := by
  unfold Safe
  rw [Int.natAbs_tdiv]
  exact (Nat.div_le_self _ _).trans_lt h

theorem widen128 (h : SignedFits 128 x) : Safe 256 x :=
  (magnitude h).trans_lt (by decide)

theorem abs256 (h : SignedFits 256 x) : Fits 256 x.natAbs :=
  (magnitude h).trans_lt (by decide)

theorem product_bound (hx : SignedFits 128 x) (hy : SignedFits 128 y) :
    (x*y).natAbs ≤ 2^254 := by
  rw [Int.natAbs_mul]
  exact (Nat.mul_le_mul (magnitude hx) (magnitude hy)).trans_eq (by decide)

theorem product_safe (hx : SignedFits 128 x) (hy : SignedFits 128 y) :
    Safe 256 (x*y) := (product_bound hx hy).trans_lt (by decide)

theorem positive_product (hx : SignedFits 128 x) (hy : SignedFits 128 y) (pos : 0 < y) :
    (x*y).natAbs < 2^254 := by
  rw [Int.natAbs_mul]
  have ly : y.natAbs < 2^127 := by unfold SignedFits at hy; omega
  have e := Nat.mul_lt_mul_of_pos_left ly (show (2:ℕ)^127 > 0 by decide)
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (magnitude hx)) (by simpa [← pow_add] using e)

theorem add_safe (hx : x.natAbs < 2^254) (hy : y.natAbs < 2^254) : Safe 256 (x+y) := by
  have := Int.natAbs_add_le x y
  unfold Safe
  omega

theorem sub_safe (hx : x.natAbs < 2^254) (hy : y.natAbs < 2^254) : Safe 256 (x-y) := by
  have := Int.natAbs_sub_le x y
  unfold Safe
  omega

end AtgCheck.Zig.Scalar
