import AtgCheck.RoundTraffic

/-! Metadata, communication and work estimates of Lemma 10.1.
The work variables include both ends of each shared message. -/
namespace AtgCheck.Halving.Scale
open Filter Finset
open scoped Topology
variable {h j b n m u v l k a x y z c r S N C K L : ℕ}

theorem traffic (C p : ℕ) : ∀ᶠ h in atTop, ∀ n k K y z : ℕ, k<K →
    y ≤ C*n*h^k →
    z*bundle h ≤ n*h^K*(C*(level h+1)^p*upper h 2*(upper h 100+upper h 8)) →
    (y+z:ℝ) ≤ (n:ℝ)*h^K*(h:ℝ)^(-0.07:ℝ) := by
  filter_upwards [eventual C,local_log p,eventually_gt_atTop 0] with h e lim hp
  intro n k K y z hk a b
  have t := bound hp.ne' (metadata e.1 hp.ne' e.2 lim hk a b)
  rw [show (-0.07:ℝ)= -((70:ℕ):ℝ)/1000 by norm_num,neg_div]
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow] using t

lemma together (j k a : ℕ) (hj : a<j) (hk : a<k)
    (q : y*upper h j ≤ S) (p : z*upper h k ≤ S) :
    (y+z)*upper h a ≤ S := by
  have f (m) (hm : a<m) : 2*upper h a ≤ upper h m := by
    rw [show (2:ℕ)=power 1 from rfl,upper,product]
    apply mono
    nlinarith only [Nat.mul_le_mul_right (unit h+1) hm,Nat.zero_le (unit h)]
  have u := (Nat.mul_le_mul_left y (f _ hj)).trans q
  have v := (Nat.mul_le_mul_left z (f _ hk)).trans p
  linarith only [u,v]

variable {I : Type} [Fintype I]

theorem totals (counts : I → ℕ) (bits : I → ℕ)
    (first : ∀ i, bits i*upper h j ≤ counts i) :
    (∑ i, bits i)*upper h j ≤ ∑ i, counts i := by
  rw [sum_mul]
  exact sum_le_sum fun i _ => first i

theorem messages (hh : h≠0) (counts active cuts extra W : I → ℕ) {X : ℝ}
    (live : (∑ i, (active i:ℝ)) ≤ X) (q : (∑ i, cuts i)*upper h 30 ≤ ∑ i, counts i)
    (t : ∀ i, extra i*upper h 70 ≤ counts i)
    (sum : ∀ i, W i ≤ active i + cuts i + extra i) :
    (∑ i, (W i:ℝ)) ≤ X+(∑ i, (counts i:ℝ))*(h:ℝ)^(-0.01:ℝ) := by
  have e := bound hh (together 30 70 10 (by decide) (by decide) q (totals counts extra t))
  rw [Nat.cast_add,Nat.cast_sum,Nat.cast_sum,Nat.cast_sum] at e
  have z := sum_le_sum (s:=univ) fun i _ => Nat.cast_le (α:=ℝ) |>.mpr (sum i)
  simp only [Nat.cast_add,sum_add_distrib] at z
  rw [show (-0.01:ℝ)= -((10:ℕ):ℝ)/1000 by norm_num,neg_div]
  linarith only [live,e,z]

omit [Fintype I] in
theorem uniform_work (hh : h≠0) {F W P : ℕ} (t : z*upper h 70 ≤ S)
    (b : x ≤ (F+2*W+z)*P) :
    (x:ℝ) ≤ ((F:ℝ)+W+S*(h:ℝ)^(-0.04:ℝ))*(2*P) := by
  have g := bound hh (show z*upper h 40 ≤ S from
    (Nat.mul_le_mul_left _ (show upper h 40 ≤ upper h 70 from
      mono (by linarith only [Nat.zero_le (unit h)]))).trans t)
  have p := Nat.cast_le (α:=ℝ) |>.mpr b
  push_cast at p
  rw [show (-0.04:ℝ)= -((40:ℕ):ℝ)/1000 by norm_num,neg_div]
  linarith only [p,mul_le_mul_of_nonneg_right g (show 0≤2*(P:ℝ) by positivity),
    show 0≤(F:ℝ)*P by positivity,show 0≤(z:ℝ)*P by positivity]

end AtgCheck.Halving.Scale
