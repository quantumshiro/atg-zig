import AtgCheck.TileSize
import AtgCheck.TileLocations
import AtgCheck.TilingBound

/-! The volume bound behind the two-error estimate. Choose the side
of the box after the precision thresholds, then take enough copies
to pay for the common denominator. -/
noncomputable section
namespace AtgCheck.Volume
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology
variable {E T C D K : Type}

open GridBox
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable [Nontrivial E] [RCLike K]

set_option maxHeartbeats 400000 in
theorem lower {b : Bundle E} {c : ℝ} (flat : AdmitsRationalPrice E) (hc : 0 ≤ c)
    (price : VolPrice K b c) : b.charge W ≤ c := by
  obtain ⟨m,hm,σ,hσ,B,get⟩ := price
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨δ,hδ,Q,n₀,step⟩ := test_tiling K flat hm (radius b) (load b) he
  obtain ⟨R,limit⟩ := exists_nat_gt ((Q + load b) / σ)
  have big := (div_lt_iff₀' hσ).mp limit
  have hl := load_pos b
  have hR : 0 < R := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero] at big
    exact (not_lt.mpr (add_nonneg (Nat.cast_nonneg _) hl)) big
  have : NeZero R := ⟨hR.ne'⟩
  let T := Centers b R
  let a := tiling b R
  let o := atPoint b R
  let z := atPoint b (R+1)
  have fit : a.fits o z := compatible b R
  have large_n : Tendsto (scale b R) atTop atTop := tendsto_atTop_mono (large b R hR) tendsto_id
  obtain ⟨r,⟨x,hx,hp⟩,fee,hn,positive⟩ := ((get T o).and
    ((large_n.eventually (denominator m (B*R) hδ)).and
      ((large_n.eventually (eventually_ge_atTop n₀)).and (eventually_gt_atTop 0)))).exists
  let n := scale b R r
  let v := Fintype.card T * r
  have ev : v = R*n := volume b R r
  have budget : (↑(Q*n) : ℝ) + load b*n ≤ σ*v := by
    rw [ev,Nat.cast_mul,Nat.cast_mul,← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right big.le (Nat.cast_nonneg _)
  have paid : precisionCost m (B*v) ≤ δ*n := by rw [ev,← mul_assoc]; exact fee
  have cmp : (R:ℝ)⁻¹ * v * b.charge W ≤ (R:ℝ)⁻¹ * (c*v) + ε*n :=
    step n hn b T (Checks b R) (Width b R) a o z fit (R:ℝ)⁻¹ (by positivity)
      (normalized b R hR) r (B*v) (σ*v) (c*v) x (exterior b R hR r) budget paid
      hx (mul_nonneg hc (Nat.cast_nonneg v)) hp
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < n from Nat.cast_pos.mpr
    (positive.trans_le (large b R hR r)))
  have scalar : (R:ℝ)⁻¹ * v = n := by
    rw [ev,Nat.cast_mul,inv_mul_cancel_left₀ (by positivity)]
  rw [scalar,mul_left_comm _ c,scalar] at cmp
  linarith only [cmp]

theorem volume_bound : VolumeBound where
  floor _ _ _ _ _ _ _ _ _ flat _ _ hc := lower flat hc

end AtgCheck.Volume
