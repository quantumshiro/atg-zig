import AtgCheck.PoleGeometry
import AtgCheck.PoleNoise
import AtgCheck.PoleLimit

/-! Corollary 8.5 for all opposite pairs on the unit sphere. For very
large denominators we use nonnegativity of price. For the other cases
the error fits into half the remaining fraction. -/
noncomputable section
namespace AtgCheck.Poles
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology

variable {E K : Type}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable [Nontrivial E] [RCLike K]

variable {b : Bundle E} {B n : ℕ} {Z G : b.Index → K}

theorem short (h : Opposite E b) (hn : 1 ≤ n) (num : n = Fintype.card b.J)
    (hz : ∀ i, Grid 2 (-(B:ℤ)) (Z i)) (hg : ∀ i, Grid 2 (4*n : ℕ) (G i))
    (hl : ∀ i, ‖b.Y K i - Z i - G i‖ ≤ ((2:ℝ)^(4*n))⁻¹) :
    2*n - P (tensorObj b.layout Z) ≤ max 2 (6 * W b.sites) * overhead B n := by
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have hb : 0 ≤ (B:ℝ) := by positivity
  have oh : 0 < overhead B n := zero_lt_one.trans_le (logs hb pn)
  by_cases big : (n:ℝ) ≤ overhead B n
  · have c := High.basics.all K E
    obtain ⟨p,ep⟩ := c.attains (c.exists_spatial ⟨selectPrice E,selected_distance E⟩)
      (tensorObj b.layout Z)
    rw [← ep]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) oh.le)
    linarith only [big,p.1.nonneg (tensorObj b.layout Z)]
  let t := fraction B n
  let L := b.Y K - Z - G
  have t0 : 0 < t := (left hb pn).1
  have th : 1-t/2-(1-t) = t/2 := by ring
  have split : Split (b.Y K) Z L G (t/2) (1-t) := by
    refine ⟨by unfold L; abel, ?_,
      .inr ⟨2,B,4*n,by norm_num [Valid],by omega,hz,hg,?_⟩,by rw [th]; positivity⟩
    · exact room hn hb (div_nonneg (fro_nonneg _) (fro_nonneg _)) (relative h num L hl)
        (lt_of_not_ge big)
    · push_cast
      exact (left hb pn).2.2
  obtain ⟨w,g⟩ := price h
  have wh : b.charge W = 2 * (n:ℝ) := by rw [num,w]
  have geom := (Barrier.result (K := K)).geometry _ b b.on_sites
  have z (x : b.Index → K) : excess b x = 0 :=
    le_antisymm ((geom.1 x 0).trans_eq (by rw [w,g,sub_self])) (le_max_left _ _)
  have pay := (Barrier.result.bound _ b b.on_sites Z L G _ _ split).2
  rw [z L,z G,mul_zero,mul_zero,zero_add,zero_add,th,wh] at pay
  apply le_of_mul_le_mul_left _ (half_pos t0)
  refine pay.trans ((mul_le_mul_of_nonneg_left (cost hb pn) (W_nonneg _)).trans ?_)
  have le : W b.sites * 6 ≤ max 2 (6 * W b.sites) := by rw [mul_comm]; exact le_max_right _ _
  linarith only [mul_le_mul_of_nonneg_left le (mul_pos t0 oh).le]

theorem coordinate : Coordinate where
  bound E _ _ _ _ _ _ _ := by
    have pos : 0 < 6 * ceiling E + 2 := by have := positive (E := E); positivity
    obtain ⟨n₀,lim⟩ := eventual pos
    refine ⟨_,n₀,pos,?_⟩
    intro K _ b h
    refine ⟨least h,?_⟩
    intro B n hn num Z hz existsG
    choose G hg hl using existsG
    have c : max 2 (6 * W b.sites) ≤ 6 * ceiling E + 2 :=
      max_le (by linarith only [positive (E := E)]) (by linarith only [width h])
    have oh : 0 ≤ overhead B n :=
      zero_le_one.trans (logs (Nat.cast_nonneg _) (by exact_mod_cast (show 0 < n from hn)))
    have bound := (short h hn num hz hg hl).trans (mul_le_mul_of_nonneg_right c oh)
    exact ⟨nonzero hn hg hl,bound,fun large small => bound.trans_lt (lim n large B small)⟩

end AtgCheck.Poles
