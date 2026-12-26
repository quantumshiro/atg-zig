import AtgCheck.LaneCenter

/-! One common change of coordinates for the whole input.
We minimize a weighted sum of the two quadratic tests. -/
noncomputable section
namespace AtgCheck.Repack
open Finset Walsh
open scoped BigOperators Classical
variable {H I J V : Type} [Field H] [Fintype H] [Fintype I] [Fintype J] [Fintype V]

lemma below [Nonempty I] (f : I → ℝ) {c : ℝ}
    (hc : (𝔼 i, f i) ≤ c) : ∃ i, f i ≤ c := by
  have q : ∑ i, f i ≤ ∑ _i : I, c := by
    rw [sum_const,card_univ,nsmul_eq_mul,← Fintype.card_mul_expect]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty q
  exact ⟨i,hi⟩

variable {R : ℕ} (f : V → Rows H I) (G : V → Finset (Finset H))
  (S : Fin R → Finset H) (M : J → H →+ Bits I)

structure Shape (R : ℕ) (G : V → Finset (Finset H)) (S : Fin R → Finset H) : Prop where
  positive : 0 < R
  small : ∀ v, ∀ g ∈ G v, g.card ≤ R
  total : ∀ v, ∑ g ∈ G v, g.card = Fintype.card H
  equal : ∀ i, (S i).card*R = Fintype.card H

def mass := (Fintype.card H:ℝ) * ∑ v, rms2 (f v)
def spread (p : Pick H J) := ∑ v, ∑ g ∈ G v, block (center (f v)) M g p
def dispersion (p : Pick H J) := ∑ v, ∑ i, (slice (center (f v)) (S i) p)^2

omit [Fintype J] in
lemma spread_nonneg (p : Pick H J) : 0 ≤ spread f G M p :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _

omit [Fintype J] in
lemma dispersion_nonneg (p : Pick H J) : 0 ≤ dispersion f S p :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

variable {M G S} [Nonempty J]

theorem avg_spread (shape : Shape R G S) (sm : Smooth M (1/R)) :
    (𝔼 p, spread f G M p) ≤ 2*mass f := by
  simp only [spread,expect_sum_comm,mass,← mul_assoc,mul_sum]
  refine sum_le_sum (fun v _ => ?_)
  have b (g) (hg : g ∈ G v) :
      (𝔼 p, block (center (f v)) M g p) ≤ 2*g.card*rms2 (f v) := by
    have rp : (0:ℝ)<R := by exact_mod_cast shape.positive
    have smol : (g.card:ℝ)*(1/R) ≤ 1 := by
      rw [← mul_div_assoc,mul_one,div_le_iff₀ rp,one_mul]
      exact_mod_cast shape.small v g hg
    exact (block_bound _ (centered _) sm (by positivity) _ smol).trans
      (mul_le_mul_of_nonneg_left (centered_le _) (by positivity))
  refine (sum_le_sum b).trans ?_
  rw [← sum_mul,← mul_sum,← Nat.cast_sum,shape.total]

theorem avg_slices (shape : Shape R G S) :
    (𝔼 p : Pick H J, dispersion f S p) ≤ mass f := by
  simp only [dispersion,expect_sum_comm,mass,mul_sum]
  have count : (∑ i, (S i).card) = Fintype.card H := by
    apply Nat.eq_of_mul_eq_mul_right shape.positive
    rw [sum_mul]
    simp [shape.equal,Nat.mul_comm]
  refine sum_le_sum (fun v _ =>
    (sum_le_sum (fun i _ => expected_slice (J:=J) (f v) (S i))).trans ?_)
  rw [← sum_mul,← Nat.cast_sum,count]

theorem simultaneous (shape : Shape R G S) (sm : Smooth M (1/R)) :
    ∃ p, dispersion f S p ≤ 2*mass f ∧ spread f G M p ≤ 4*mass f := by
  have est : (𝔼 p, (2*dispersion f S p + spread f G M p)) ≤ 4*mass f := by
    rw [expect_add_distrib,← mul_expect]
    linarith [avg_spread f shape sm,avg_slices (J:=J) f shape]
  obtain ⟨p,h⟩ := below _ est
  exact ⟨p,by linarith [spread_nonneg f G M p],by linarith [dispersion_nonneg f S p]⟩

end AtgCheck.Repack
