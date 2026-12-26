import AtgCheck.StageDescent

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

/-! The obstruction used by §15 must be available before selecting
a flat in the next dimension. Only a price on F itself is requested. -/

open Poles
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]
variable {b : Bundle F} {B E : ℕ} {Z : b.Index → ℝ} {r : ℝ}

/-- Coordinate barrier with the premise restricted to the current
flat. All tensors and prices in the proof are real. -/
theorem coordinate (flat : AdmitsRationalPrice F) (op : Opposite F b)
    (he : 1 ≤ E) (num : E = Fintype.card b.J)
    (hz : ∀ i, Grid 2 (-(B:ℤ)) (Z i))
    (hc : ∀ i, Close (20*E) (18*E) (b.Y ℝ i) (Z i))
    (pay : Frame.cost b.layout Z r) :
    2*E-r ≤ max 2 (6 * W b.sites) * overhead B E := by
  choose G hg hl using fun i => (hc i).weaken
    (show 4*E ≤ 20*E by omega) (show 4*E ≤ 18*E by omega)
  have pn : (0:ℝ) < E := by exact_mod_cast (show 0 < E from he)
  have hb : 0 ≤ (B:ℝ) := by positivity
  have oh : 0 < overhead B E := zero_lt_one.trans_le (logs hb pn)
  have c := High.basics.all ℝ F
  obtain ⟨p,ep⟩ := c.attains (c.exists_spatial flat) (tensorObj b.layout Z)
  have paid : P (tensorObj b.layout Z) ≤ r :=
    ep.ge.trans (pay p (tensorObj_ne.mpr (nonzero he hg hl)))
  apply (sub_le_sub_left paid (2*E)).trans
  by_cases big : (E:ℝ) ≤ overhead B E
  · rw [← ep]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) oh.le)
    linarith only [big,p.1.nonneg (tensorObj b.layout Z)]
  let t := fraction B E
  let L := b.Y ℝ - Z - G
  have t0 : 0 < t := (left hb pn).1
  have th : 1-t/2-(1-t) = t/2 := by ring
  have split : Split (b.Y ℝ) Z L G (t/2) (1-t) := by
    refine ⟨by unfold L; abel, ?_,
      .inr ⟨2,B,4*E,by norm_num [Valid],by omega,hz,hg,?_⟩,by rw [th]; positivity⟩
    · exact room he hb (div_nonneg (fro_nonneg _) (fro_nonneg _)) (relative op num L hl)
        (lt_of_not_ge big)
    push_cast
    exact (left hb pn).2.2
  obtain ⟨w,g⟩ := Poles.price op
  have wh : b.charge W = 2 * (E:ℝ) := by rw [num,w]
  have sharp := Barrier.sharp (K:=ℝ) flat
  have geom := sharp.geometry _ b b.on_sites
  have z (x : b.Index → ℝ) : excess b x = 0 :=
    le_antisymm ((geom.1 x 0).trans_eq (by rw [w,g,sub_self])) (le_max_left _ _)
  have k := (sharp.bound _ b b.on_sites Z L G _ _ split).2
  rw [z L,z G,mul_zero,mul_zero,zero_add,zero_add,th,wh] at k
  apply le_of_mul_le_mul_left _ (half_pos t0)
  refine k.trans ((mul_le_mul_of_nonneg_left (cost hb pn) (W_nonneg _)).trans ?_)
  have le : W b.sites * 6 ≤ max 2 (6 * W b.sites) := by rw [mul_comm]; exact le_max_right _ _
  linarith only [mul_le_mul_of_nonneg_left le (mul_pos t0 oh).le]

theorem obstruction (flat : AdmitsRationalPrice F) :
    ∃ n : ℕ, ∀ E ≥ n, ∀ B ≤ E^2, ∀ b : Bundle F, Opposite F b → E = Fintype.card b.J →
      ∀ (Z : b.Index → ℝ), (∀ i, Grid 2 (-(B:ℤ)) (Z i)) →
      (∀ i, Close (20*E) (18*E) (b.Y ℝ i) (Z i)) →
      ∀ r : ℝ, Frame.cost b.layout Z r → 2*E - Real.sqrt E < r := by
  have pos : 0 < 6 * ceiling F + 2 := by have := positive (E:=F); positivity
  obtain ⟨n,hn⟩ := eventual pos
  refine ⟨n+1,?_⟩
  intro E h B hB b op num Z z c r p
  have e : 1 ≤ E := by omega
  have size : max 2 (6*W b.sites) ≤ 6*ceiling F+2 :=
    max_le (by linarith only [positive (E:=F)]) (by linarith only [width op])
  have oh : 0 ≤ overhead B E :=
    zero_le_one.trans (logs (Nat.cast_nonneg _) (by exact_mod_cast (show 0 < E from e)))
  have d := (coordinate flat op e num z c p).trans (mul_le_mul_of_nonneg_right size oh)
  linarith only [d,hn E (by omega) B hB]

end AtgCheck.Feedback
