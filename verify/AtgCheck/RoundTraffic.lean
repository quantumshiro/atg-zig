import AtgCheck.RoundGraph

/-! Count metadata for headers and for the position records separately.
Both are charged to one graph block before summing over blocks. -/
namespace AtgCheck.Halving.Scale
open Filter Finset
open scoped Topology
variable {h j b n m u v l k a x y z c r S N C K L : ℕ}

lemma under (sz : 64≤unit h) (hh : h≠0) (hc : C≤power (unit h)) :
    C*(2*upper h 70) ≤ h := by
  apply le_trans (Nat.mul_le_mul_right _ hc)
  apply le_trans _ (bracket hh).1
  rw [show (2:ℕ)=power 1 from rfl,upper,lower,product,product]
  apply mono
  linarith only [sz]

theorem headers (sz : 64≤unit h) (hh : h≠0) (hc : C≤power (unit h))
    (hk : k<K) (a : x≤C*n*h^k) :
    x*(2*upper h 70) ≤ n*h^K := by
  calc
    _ ≤ C*n*h^k*(2*upper h 70) := Nat.mul_le_mul_right _ a
    _ = n*h^k*(C*(2*upper h 70)) := by ring
    _ ≤ n*h^k*h := Nat.mul_le_mul_left _ (under sz hh hc)
    _ = n*h^(k+1) := by rw [pow_succ,mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hh) hk)

lemma scans (sz : 64≤unit h) (hc : C≤power (unit h)) (hp : x≤power (unit h)) :
    C*x*upper h 2*(upper h 100+upper h 8)*(2*upper h 70) ≤ bundle h := by
  have le : upper h 8 ≤ upper h 100 := by
    apply mono
    linarith only [sz]
  have t : upper h 100+upper h 8 ≤ 2*upper h 100 := by omega
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _
    (Nat.mul_le_mul hc hp)) t))
  apply le_trans _ (approximations h).1
  conv_lhs =>
    arg 1
    arg 2
    arg 1
    change power 1
  conv_lhs =>
    arg 2
    arg 1
    change power 1
  simp only [upper,lower,product]
  apply mono
  linarith only [sz]

theorem metadata (sz : 64≤unit h) (hh : h≠0)
    (hc : C≤power (unit h)) (hp : x≤power (unit h)) (hk : k<K)
    (a : y≤C*n*h^k)
    (b : z*bundle h ≤ n*h^K*(C*x*upper h 2*(upper h 100+upper h 8))) :
    (y+z)*upper h 70 ≤ n*h^K := by
  have hy := headers sz hh hc hk a
  let t := C*x*upper h 2*(upper h 100+upper h 8)
  have hz : z*(2*upper h 70) ≤ n*h^K := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<bundle h from positive _)
    calc
      _ = z*bundle h*(2*upper h 70) := by ring
      _ ≤ n*h^K*t*(2*upper h 70) := Nat.mul_le_mul_right _ b
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (scans sz hc hp)
  linarith only [hy,hz]

end AtgCheck.Halving.Scale
