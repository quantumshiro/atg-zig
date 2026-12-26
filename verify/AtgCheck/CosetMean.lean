import AtgCheck.HighGrid

/-! The group tables sharing a new base average over the remaining
high indices and all low coordinates. Each low coset moves intact. -/
noncomputable section
namespace AtgCheck.Repack
open Finset Walsh
open scoped BigOperators Classical
variable {H I J V : Type} [Field H] [Fintype H] [Fintype I] [Fintype J] [Fintype V]

namespace Grid
variable (c : Grid H V) (f : V → Rows H I) (M : J → H →+ Bits I)
  (p : Pick H J) (v : V) (k : Fin (c.low v))

def total (q : Fin c.Q) (i : Bits I) := work (f v) M (c.region v (q,k)) p i

omit [Fintype H] [Fintype V] [Fintype J] in
lemma sum_regions :
    (∑ q, 𝔼 i, c.total f M p v k q i) =
      ∑ j : Fin (c.t v), slice (f v) (c.stripe (c.residue v (k,j))) p := by
  simp only [total,low_coset,slice,region,stripe,sum_image (c.digits_inj v _).injOn,
    sum_image (c.stripe_inj _).injOn]
  rw [sum_comm]
  rfl

variable {p v} {x : ℝ}

omit [Fintype J] in
theorem sum_good (hv : v ∉ bad f c.stripe x p) :
    (∑ q, 𝔼 i, c.total f M p v k q i) ≤ (c.t v:ℝ)*(c.Q*(μ (f v)+x)) := by
  rw [sum_regions]
  have b (j : Fin (c.t v)) := good f c.stripe x p hv (c.residue v (k,j))
  simpa only [stripe_size,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    using sum_le_sum (s:=univ) (fun j _ => b j)

omit [Fintype J] in
theorem mean_good (hv : v ∉ bad f c.stripe x p) (hx : 0≤x)
    (limit : (c.t v:ℝ)*μ (f v) ≤ c.R*x) :
    (𝔼 q, 𝔼 i, c.total f M p v k q i) ≤ 2*c.R*x := by
  have lo : (c.t v:ℝ) ≤ c.R := by exact_mod_cast Nat.le_of_dvd c.rpos (c.divides v)
  have q : 0<c.Q := Nat.pos_of_mul_pos_right (c.height.symm ▸ Fintype.card_pos)
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,div_le_iff₀ (by positivity)]
  refine (c.sum_good f M k hv).trans ?_
  linarith only [mul_le_mul_of_nonneg_right limit (Nat.cast_nonneg c.Q),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right lo hx) (Nat.cast_nonneg c.Q)]

end Grid
end AtgCheck.Repack
