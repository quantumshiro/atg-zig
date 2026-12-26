import AtgCheck.BalancedLanes

/-! Recover the centered test for every affine candidate using only the
reported raw second moment, the base total and the public group size. -/
noncomputable section
namespace AtgCheck.Repack
open Finset Walsh
open scoped BigOperators Classical
variable {H I J V : Type} [Field H] [Fintype H] [Fintype I]

namespace Grid
variable (c : Grid H V) (f : V → Rows H I) (M : J → H →+ Bits I)
  (p : Pick H J) (v : V)

def lanes (H I : Type) [Fintype H] [Fintype I] : ℝ :=
  Fintype.card H * (Fintype.card (Bits I) : ℝ)

def rowSum (a : Rows H I) := ∑ x, ∑ i, a x i

omit [Field H] in
lemma row_mean (a : Rows H I) : rowSum a = lanes H I * μ a := by
  rw [rowSum, lanes, μ, mul_comm (Fintype.card H : ℝ), mul_assoc, Fintype.card_mul_expect]
  simp only [mul_sum,mean,Fintype.card_mul_expect]

omit [Fintype H] in
lemma slice_sum (g : Finset H) :
    (∑ i, work (f v) M g p i) = (Fintype.card (Bits I):ℝ) * slice (f v) g p := by
  rw [← low_coset (f v) M g p, Fintype.card_mul_expect]

lemma regions_total :
    (∑ g ∈ c.groups v, ∑ i, work (f v) M g p i) = rowSum (f v) := by
  let m := fun x => (Fintype.card (Bits I):ℝ) * mean (f v (send p.1 p.2.1 x))
  have eq (g : Finset H) : (∑ i, work (f v) M g p i) = ∑ x ∈ g, m x := by
    rw [slice_sum, slice, mul_sum]
  simp only [eq, groups, sum_image (c.region_inj v).injOn, region,
    sum_image (c.digits_inj v _).injOn, Fintype.sum_prod_type, digits]
  have merge (q : Fin c.Q) :
      (∑ k, ∑ j, m (c.order (q, c.residue v (k,j)))) = ∑ i, m (c.order (q,i)) := by
    simpa only [Fintype.sum_prod_type] using
      Equiv.sum_comp (c.residue v) (fun i => m (c.order (q,i)))
  simp_rw [merge]
  have a := Equiv.sum_comp c.order m
  rw [Fintype.sum_prod_type] at a
  rw [a]
  let e : H ≃ H := (Equiv.mulLeft₀ p.1.val p.1.property).trans (Equiv.addRight p.2.1)
  exact Fintype.sum_equiv e _ _ (fun x => by
    simp only [m, mean, Fintype.card_mul_expect]
    rfl)

omit [Field H] in
lemma group_multiplicity :
    ((c.groups v).card:ℝ) * Fintype.card (Bits I) * c.t v = lanes H I := by
  rw [group_count, lanes, ← c.height]
  rw [← c.factor v]
  push_cast
  ring

def raw (v : V) := ∑ g ∈ c.groups v, ∑ i, work (f v) M g p i ^ 2

theorem recover :
    lanes H I * (lanes H I * c.raw f M p v - (c.t v:ℝ) * rowSum (f v)^2) =
      lanes H I ^ 2 * ∑ g ∈ c.groups v, ∑ i,
        (work (f v) M g p i - g.card*μ (f v))^2 := by
  have group (g : Finset H) (hg : g ∈ c.groups v) : g.card = c.t v := by
    obtain ⟨q,_,rfl⟩ := mem_image.mp hg
    exact c.group_size v q
  have sub (g : Finset H) (hg : g ∈ c.groups v) :
      (∑ i, (work (f v) M g p i - g.card*μ (f v))^2) =
        (∑ i, work (f v) M g p i ^ 2) -
        2*(∑ i, work (f v) M g p i)*((c.t v:ℝ)*μ (f v)) +
        Fintype.card (Bits I)*((c.t v:ℝ)*μ (f v))^2 := by
    rw [group g hg]
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
      nsmul_eq_mul, ← sum_mul, ← mul_sum]
  rw [sum_congr rfl sub, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← sum_mul, ← mul_sum, regions_total, row_mean, raw]
  linear_combination -(lanes H I ^ 2 * (c.t v:ℝ) * μ (f v)^2) *
    (c.group_multiplicity (I:=I) v)

end Grid
end AtgCheck.Repack
