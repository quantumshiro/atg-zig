import AtgCheck.HighMix
import AtgCheck.ShearList

/-! Shared affine choices. Pointwise second-moment bounds, with
correlation from two different rows estimated by the shear bias. -/
noncomputable section
namespace AtgCheck.Repack
open Finset Walsh
open scoped BigOperators Classical
variable {H I J V : Type} [Field H] [Fintype H] [Fintype I] [Fintype J] [Fintype V]

def Smooth (M : J → H →+ Bits I) (δ : ℝ) :=
  ∀ x y : H, x ≠ y → ∀ b : Bits I, b ≠ 0 →
    |𝔼 j, wave b (M j x + M j y)| ≤ δ

omit [Fintype H] in
theorem smooth_of_field {F K : Type} [Fintype K] [Field F]
    (code : Bits K ≃+ F) (hi : H →+ F) (lo : F →+ Bits I)
    (inj : Function.Injective hi) (sur : Function.Surjective lo)
    {r : ℕ} {l : List (Bits K)}
    (h : Bias.Good r nonconstant l) (hr : 0<r) (hn : 0<l.length) :
    Smooth (fun i : Fin l.length => shear code hi lo l[i.val]) (1/r) := by
  intro x y xy b hb
  have adj (f : H →+ Bits I) : f (x-y) = f x + f y := by
    rw [map_sub,sub_eq_add_neg,neg_eq_of_add_eq_zero_right (twice (f y))]
  simpa only [adj] using field_list code hi lo inj sur h hr hn (sub_ne_zero.mpr xy) hb

abbrev Pick (H J : Type) [Zero H] := Scale H × H × J

lemma prod_avg (f : I × J → ℝ) : (𝔼 p, f p) = 𝔼 i, 𝔼 j, f (i,j) := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,Fintype.card_prod,
    Nat.cast_mul,← sum_div]
  ring

lemma pick_avg (f : Pick H J → ℝ) :
    (𝔼 p, f p) = 𝔼 a, 𝔼 b, 𝔼 j, f (a,b,j) := by
  rw [prod_avg]
  exact expect_congr rfl fun _ _ => prod_avg _

abbrev Rows (H I : Type) := H → Bits I → ℝ
def rms2 (f : Rows H I) := 𝔼 x, area (f x)
def Centered (f : Rows H I) := (𝔼 x, mean (f x)) = 0

variable (f : Rows H I) (M : J → H →+ Bits I)

def atLane (p : Pick H J) (i : Bits I) (x : H) :=
  f (send p.1 p.2.1 x) (i + M p.2.2 x)

omit [Field H] in
lemma energy_nonneg : 0 ≤ rms2 f :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _

variable [Nonempty J]

lemma diagonal (x : H) :
    (𝔼 p, 𝔼 i, atLane f M p i x * atLane f M p i x) = rms2 f := by
  have shift (g : Bits I → ℝ) (z : Bits I) :
      (𝔼 i, g (i+z)*g (i+z)) = area g := by
    simp only [← sq,area]
    exact Fintype.expect_equiv (Equiv.addRight z) _ _ (fun _ => rfl)
  rw [pick_avg]
  simp only [atLane,shift,Fintype.expect_const]
  exact marginal (fun q => area (f q)) x

variable {M} {δ : ℝ}

theorem pair (cf : Centered f) (sm : Smooth M δ) (hd : 0 ≤ δ) {x y : H} (xy : x ≠ y) :
    (𝔼 p, 𝔼 i, atLane f M p i x * atLane f M p i y) ≤ δ*rms2 f := by
  rw [pick_avg]
  refine (avg_mono (fun a => avg_mono (fun b => mix_upper
    (f (send a b x)) (f (send a b y)) (fun j => M j x) (fun j => M j y)
    hd (sm x y xy)))).trans ?_
  have start := distinct (fun i => mean (f i)) cf xy
  have m (u : H) := marginal (fun i => area (f i)) u
  simp only [expect_add_distrib,← mul_expect,m]
  unfold rms2
  linarith

end AtgCheck.Repack
