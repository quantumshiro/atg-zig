import AtgCheck.Repeat

/-!
## Splitting a signed expansion before taking powers

Exponents below zero contribute to a single integral layer together
with the small error. Exponents at least k are absorbed by the divisible
error. The latter, divided by 2^k, has a bound independent of all input
exponents. The remaining layers each use one signed restriction.
-/
noncomputable section
namespace AtgCheck.Paper
open OAI.NumberTheory.HeckeWeil.Flats
open scoped Classical
namespace Digit
variable {I X : Type} [Fintype I] {q k : ℕ} {u : X → ℚ} {w : I → X → ℚ}

lemma classify (k : ℕ) (z : ℤ) : ∃ (d : ℕ) (l m b : ℚ),
    d ≤ k ∧ |l| ≤ 1 ∧ Coeff 0 m ∧ (∃ a : ℤ, b = a) ∧
    (2:ℚ)^z = l + 2^d * m + 2^k * b := by
  rcases lt_or_ge z 0 with h | h
  · exact ⟨0,2^z,0,0, Nat.zero_le _, by
      rw [abs_of_pos (by positivity)]
      exact (zpow_lt_one_of_neg₀ (by norm_num) h).le,
      Coeff.zero, ⟨0, by simp⟩, by simp⟩
  lift z to ℕ using h
  rw [zpow_natCast]
  by_cases hz : z ≤ k
  · exact ⟨z,0,1,0,hz,by simp,Coeff.one,⟨0,by simp⟩,by simp⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hz)
  exact ⟨0,0,0,2^n,Nat.zero_le _,by simp,Coeff.zero,⟨2^n,by simp⟩,by simp [pow_add]⟩

lemma partition (hu : ∀ x, Coeff q (u x)) (hw : ∀ i x, Coeff q (w i x))
    (z : I → ℤ) (hn : ∀ x, Near k (u x) (∑ i, 2^z i * w i x)) :
    ∃ (d : I → ℕ) (l m : I → ℚ) (e : X → ℚ) (b : X → ℤ),
      (∀ i, d i ≤ k) ∧ (∀ i, |l i| ≤ 1) ∧ (∀ i, Coeff 0 (m i)) ∧
      (∀ x, |e x| ≤ (2:ℚ)^(-(k:ℤ))) ∧
      (∀ x, ∃ y : ℤ, e x + ∑ i, l i * w i x = y) ∧
      ∀ x, u x = (e x + ∑ i, l i * w i x) + 2^k * b x + ∑ i, 2^d i * (m i * w i x) := by
  choose d l m a hd hl hm ha he using fun i => classify k (z i)
  choose A hA using ha
  choose W hW using fun i x => (hw i x).whole
  choose Z hZ using hn
  let e (x : X) := u x - (∑ i, 2^z i * w i x) - 2^k * Z x
  let b (x : X) := Z x + ∑ i, A i * W i x
  have eq (x : X) :
      u x = (e x + ∑ i, l i * w i x) + 2^k * b x + ∑ i, 2^d i * (m i * w i x) := by
    simp only [e, b, he, hA, hW, Int.cast_add, Int.cast_sum, Int.cast_mul, add_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  refine ⟨d,l,m,e,b,hd,hl,hm,hZ,fun x => ?_,eq⟩
  obtain ⟨U,hU⟩ := (hu x).whole
  choose M hM using fun i => (hm i).whole
  refine ⟨U - 2^k * b x - ∑ i, 2^d i * (M i * W i x), ?_⟩
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_sum,
    ← hW, ← hM, ← hU, eq]
  ring

lemma small_fraction {a y : ℚ} (ha : |a| ≤ 1) (hy : Coeff q y) : |a*y| ≤ 2^q := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg y) ha).trans hy.bound

lemma quotient_bound (hi : Fintype.card I ≤ 2^q) {x e : ℚ} {b : ℤ}
    {d : I → ℕ} {l m v : I → ℚ}
    (hx : Coeff q x) (he : |e| ≤ (2:ℚ)^(-(k:ℤ))) (hd : ∀ i, d i ≤ k)
    (hl : ∀ i, |l i| ≤ 1) (hm : ∀ i, Coeff 0 (m i)) (hv : ∀ i, Coeff q (v i))
    (eq : x = (e + ∑ i, l i * v i) + 2^k * b + ∑ i, 2^d i * (m i * v i)) :
    |(b:ℚ)| ≤ 2^(q+q+2) := by
  have hc : Nat.clog 2 (Nat.card I) ≤ q := by
    rw [Nat.card_eq_fintype_card]
    exact (Nat.clog_le_iff_le_pow (by decide)).mpr hi
  have small := abs_sum_bits (n := q+q) (fun i => small_fraction (hl i) (hv i)) (by omega)
  have large := abs_sum_bits (m := k+q) (n := k+(q+q)) (fun i =>
    ((Stamp.Lattice.pow_coeff (d i)).mul ((hm i).mul (hv i))).bound.trans
      (pow_le_pow_right₀ (by norm_num) (by have := hd i; omega))) (by omega)
  let C : ℚ := 2^(k+(q+q))
  have hx' : |x| ≤ C := hx.bound.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have he' : |e| ≤ C := by
    refine he.trans ?_
    unfold C
    rw [← zpow_natCast]
    exact pow2_zmono (by omega)
  have hs : |∑ i, l i * v i| ≤ C :=
    small.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have h : |2^k * (b:ℚ)| ≤ C+C+C+C := by
    rw [show 2^k * (b:ℚ) = x - (e + ∑ i, l i * v i) - ∑ i, 2^d i * (m i * v i) by rw [eq]; ring]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ?_) large)
    rw [add_assoc]
    exact add_le_add hx' ((abs_add_le _ _).trans (add_le_add he' hs))
  rw [abs_mul, abs_of_pos (by positivity : (0:ℚ) < 2^k)] at h
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < 2^k)
  refine h.trans (le_of_eq ?_)
  unfold C
  rw [pow_add _ k, pow_add _ (q+q)]
  ring

/-- No dependence on max |z|. All growth parameters are in terms of the
number of digits, the unsigned height and the requested accuracy. -/
theorem layers (hi : Fintype.card I ≤ 2^q) (hu : ∀ x, Coeff q (u x))
    (hw : ∀ i x, Coeff q (w i x)) (z : I → ℤ)
    (hn : ∀ x, Near k (u x) (∑ i, 2^z i * w i x)) (h : ℕ) (hh : q+q+2 ≤ h) :
    Nonempty (Layers u w (Option (Option I)) k h) := by
  obtain ⟨d,l,m,e,b,hd,hl,hm,he,whole,eq⟩ := partition hu hw z hn
  let D : Option (Option I) → ℕ
    | none => 0
    | some none => k
    | some (some i) => d i
  let A : Option (Option I) → X → ℚ
    | none, x => e x + ∑ i, l i * w i x
    | some none, x => b x
    | some (some i), x => m i * w i x
  let C : Option (Option I) → I → ℚ
    | none, i => l i
    | some none, _ => 0
    | some (some i), j => if i = j then m i else 0
  let E : Option (Option I) → X → ℚ
    | none, x => e x
    | some none, x => b x
    | some (some _), _ => 0
  refine ⟨D,A,C,E,?_,?_,?_,?_,?_⟩
  · rintro (_ | (_ | i)) x
    · exact whole x
    · exact ⟨b x,rfl⟩
    · exact ((hm i).mul (hw i x)).whole
  · intro x
    simp only [Fintype.sum_option, D, A, pow_zero, one_mul]
    rw [← add_assoc]
    exact eq x
  · rintro (_ | (_ | i)) x <;> simp [A, E, C, ite_mul]
  · intro j i x
    refine (small_fraction (a := C j i) ?_ (hw i x)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    rcases j with _ | (_ | r)
    · exact hl i
    · simp [C]
    · simp only [C]; split
      · simpa only [pow_zero] using (hm r).bound
      · simp
  · rintro (_ | (_ | i)) x
    · refine (he x).trans (pow2_zmono ?_)
      simp [D]
    · have bound := quotient_bound hi (hu x) (he x) hd hl hm (fun i => hw i x) (eq x)
      simp only [D, E, add_sub_cancel_right, zpow_natCast]
      exact bound.trans (pow_le_pow_right₀ (by norm_num) hh)
    · simp [E]; positivity

theorem repeat_test (hi : Fintype.card I ≤ 2^q) [Fintype X] (hx : Fintype.card X ≤ 2^q)
    (hu : ∀ x, Coeff q (u x)) (hw : ∀ i x, Coeff q (w i x)) (z : I → ℤ)
    (hn : ∀ x, Near k (u x) (∑ i, 2^z i * w i x))
    {h t : ℕ} (hh : q+q+2 ≤ h) (hk : 20*h*t ≤ k)
    (B : Type) [Fintype B] [Nonempty B] :
    Stamp.Test (h*Fintype.card B) (Sparse.vector (t := t) (B := B) w)
      (fun x => ∏ i, u (x i)) := by
  obtain ⟨L⟩ := layers hi hu hw z hn h hh
  have e : 2^q+1+1 ≤ (2:ℕ)^h := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) (show q+2 ≤ h by omega))
    rw [pow_add]
    have : 0 < (2:ℕ)^q := by positivity
    omega
  exact L.test (by omega) hk (fun x => (hu x).mono (by omega)) (by omega)
    (by rw [Fintype.card_option]; omega) (by simp only [Fintype.card_option]; omega) B

end Digit
end AtgCheck.Paper
