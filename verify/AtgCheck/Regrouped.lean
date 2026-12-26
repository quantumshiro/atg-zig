import AtgCheck.Displace

/-! Relate the new base/lane indexing to the sums of the simultaneous
coordinate selection theorem. The low part is never consumed. -/
noncomputable section
namespace AtgCheck.Repack
open Finset Walsh
open scoped BigOperators Classical
variable {H I J V W : Type} [Field H] [Fintype H] [Fintype I] [Fintype V] [Fintype W]
  {c : Grid H V} {f : V → Rows H I} {M : J → H →+ Bits I} {p : Pick H J}
  {N : Network V} {x D : ℝ} {R : ℕ}

abbrev Grid.Root (c : Grid H V) := Σ v, Fin (c.low v)
abbrev Grid.Lane (c : Grid H V) (I : Type) := Fin c.Q × Bits I

namespace Grid
variable (c f M p)

def amount (z : c.Root) (l : c.Lane I) := c.total f M p z.1 z.2 l.1 l.2
def deltaSq (z : c.Root) (l : c.Lane I) :=
  (c.amount f M p z l - c.t z.1*μ (f z.1))^2

lemma expanded :
    deviations f c.groups M p = ∑ z, ∑ l, c.deltaSq f M p z l := by
  simp only [deviations,groups,sum_image (c.region_inj _).injOn,c.group_size,
    Fintype.sum_sigma,Fintype.sum_prod_type,deltaSq,amount,total]
  exact sum_congr rfl fun _ _ => sum_comm

omit [Field H] [Fintype H] in
lemma card_root : Fintype.card c.Root = ∑ v, c.low v := by
  simp [Root,Fintype.card_sigma]

omit [Field H] [Fintype H] [Fintype V] in
lemma card_lane : Fintype.card (c.Lane I) = c.Q*Fintype.card (Bits I) := by
  unfold Lane
  rw [Fintype.card_prod,Fintype.card_fin]

end Grid

variable (a : Balanced N f M R x D c p)
include a

lemma positions : Fintype.card V*Fintype.card H * Fintype.card (Bits I) ≤
    Fintype.card c.Root * Fintype.card (c.Lane I) * R ∧
    Fintype.card c.Root * Fintype.card (c.Lane I) * R ≤
      6 * (Fintype.card V*Fintype.card H*Fintype.card (Bits I)) := by
  rw [Grid.card_root,Grid.card_lane,← c.height,← a.scale]
  constructor
  · convert Nat.mul_le_mul_right (c.Q*Fintype.card (Bits I)*c.R) a.number.1 using 1 <;> ring
  · convert Nat.mul_le_mul_right (c.Q*Fintype.card (Bits I)*c.R) a.number.2 using 1 <;> ring

lemma mass_bound : ∑ z, ∑ l, c.deltaSq f M p z l ≤ 4*squared f := by
  rw [← c.expanded]
  exact a.energy

lemma normal {z : c.Root} (hz : z.1 ∉ bad f c.stripe x p) :
    (𝔼 l, c.amount f M p z l) ≤ 2*R*x := by
  rw [prod_avg]
  exact a.ordinary z.1 hz z.2

end AtgCheck.Repack
