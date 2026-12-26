import AtgCheck.S16PlaneLaw
import AtgCheck.S16Line

/-! A constant-loss form of the geometric two-error lower bound.
The estimates on the small error and denominator make the loss
independent of the number of entries and the tensor power. -/
noncomputable section
namespace AtgCheck.Transfer
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open scoped Classical
open Finset PerCopy
variable {S I J : Type} {t q b : ℕ} {E : ℝ}

def fraction (E : ℝ) (b q : ℕ) := 6 * Real.sqrt E + (b:ℝ) / q

theorem fraction_pos (E : ℝ) (b q : ℕ) : 0 ≤ fraction E b q := by unfold fraction; positivity

namespace Euclidean
open Target
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]

lemma stability (flat : AdmitsRationalPrice F) (s : Finset F) (B : Bundle F)
    (on : B.On s) (Z L G : B.Index → ℂ) (b q : ℕ) (hq : 0 < q)
    (eq : B.Y ℂ = Z + L + G) (hz : ∀ i, Grid 2 (-(b:ℤ)) (Z i))
    (hg : ∀ i, Grid 2 q (G i)) :
    let α := Real.logb 2 (1+3*(fro L/fro (B.Y ℂ)))
    let β := (b:ℝ)/(b+q:ℝ)
    α+β < 1 → Z ≠ 0 ∧ (1-α-β)*(B.charge W - P (tensorObj B.layout Z)) ≤
      (α+β) * Metric.diam (s : Set F) * bits B.Index + W s * Real.logb 2 3 := by
  intro a c lt
  have split : Split (B.Y ℂ) Z L G a c :=
    ⟨eq,le_rfl,.inr ⟨2,b,q,by norm_num [Valid],hq.ne',hz,hg,rfl⟩,by linarith⟩
  exact ⟨((Barrier.sharp flat).bound s B on Z L G a c split).1,
    (Barrier.sharp flat).trace_bound s B on Z L G a c split⟩

theorem lower_with (flat : AdmitsRationalPrice F) (B : Bundle F) {s : Finset F} (on : B.On s)
    (hw : W s ≤ 3) (hq : 0 < q)
    (hs : fraction E b q ≤ 1/2) (hsmall : 3*fraction E b q*(t*bits B.Index) ≤ 1) :
    Lower (bound (B.layout.pow t)) (power B t) q b E (t*B.charge W - 14) := by
  intro z l g u eq hz hg hl cost
  let Y := (copies B t).Y ℂ
  let Z := reindex B t z
  let L := reindex B t l
  let G := reindex B t g
  let e := fro L/fro Y
  let r := errorRate e b q
  have den : 1 ≤ fro Y := by
    rw [square_eq]
    exact Real.one_le_sqrt.mpr (norm_ge B t)
  have herr : e ≤ Real.sqrt E :=
    (div_le_self (fro_nonneg L) den).trans (square_le L ((norm B l).le.trans hl))
  have le : r ≤ fraction E b q := by
    apply (rate_le (div_nonneg (fro_nonneg L) (fro_nonneg Y))
      (Nat.cast_nonneg b) (by exact_mod_cast hq : 0 < (q:ℝ))).trans
    unfold fraction
    gcongr
  obtain ⟨nz,bill⟩ := stability flat s (copies B t) (PerCopy.on B on t)
    Z L G b q hq (Target.add B eq) (fun i => by simpa [Grid,Robust.DivBy,Z,reindex] using hz (index B t i))
    (fun i => by simpa [Grid,Robust.DivBy,G,reindex] using hg (index B t i)) (le.trans_lt (by linarith))
  have hn : z ≠ 0 := by
    intro h
    exact nz (funext fun i => congrFun h _)
  have pu : P (tensorObj (copies B t).layout Z) ≤ u := by
    rw [format B z]
    have c := High.basics.all ℂ F
    obtain ⟨p,ep⟩ := c.attains (c.exists_spatial flat) (tensorObj (B.layout.pow t) z)
    rw [← ep]
    exact all.mp cost p (tensorObj_ne.mpr hn)
  have nn := bits_nonneg B.Index
  have p := fraction_pos E b q
  have pay : r*Metric.diam (s:Set F)*bits (copies B t).Index ≤ 1 := by
    rw [PerCopy.size]
    refine le_trans ?_ hsmall
    rw [mul_comm 3]
    gcongr
    exact diameter hw
  have add : W s*Real.logb 2 3 ≤ 6 :=
    (mul_le_mul hw PerCopy.log_three_le
      (Real.logb_nonneg (by norm_num) (by norm_num)) (by norm_num)).trans_eq (by norm_num)
  rw [PerCopy.weight] at bill
  have total : (1-r)*(t*B.charge W - P (tensorObj (copies B t).layout Z)) ≤ 7 := by
    unfold r errorRate
    rw [sub_add_eq_sub_sub]
    exact bill.trans ((add_le_add pay add).trans_eq (by norm_num))
  by_contra! bad
  have lt : 14 < t*B.charge W - P (tensorObj (copies B t).layout Z) := by linarith
  have high := mul_lt_mul_of_pos_left lt (by linarith : 0 < 1-r)
  linarith

theorem lower (B : Bundle F) {s : Finset F} (on : B.On s)
    (hw : W s ≤ 3) (hq : 0 < q)
    (hs : fraction E b q ≤ 1/2) (hsmall : 3*fraction E b q*(t*bits B.Index) ≤ 1) :
    Lower (bound (B.layout.pow t)) (power B t) q b E (t*B.charge W - 14) :=
  lower_with ⟨selectPrice F,selected_distance F⟩ B on hw hq hs hsmall

end Euclidean

namespace PlaneLaw
open Target

theorem lower (B : Bundle Plane) {s : Finset Plane} (on : B.On s)
    (hw : W s ≤ 3) (hq : 0 < q)
    (hs : fraction E b q ≤ 1/2) (hsmall : 3*fraction E b q*(t*bits B.Index) ≤ 1) :
    Lower (Laurent.Bound (B.layout.pow t)) (power B t) q b E (t*B.charge W - 14) :=
  Euclidean.lower B on hw hq hs hsmall

end PlaneLaw

namespace LineLaw
open Target

theorem lower (B : Bundle ℝ) {s : Finset ℝ} (on : B.On s)
    (hw : W s ≤ 3) (hq : 0 < q)
    (hs : fraction E b q ≤ 1/2) (hsmall : 3*fraction E b q*(t*bits B.Index) ≤ 1) :
    Lower (Euclidean.bound (B.layout.pow t)) (power B t) q b E (t*B.charge W - 14) :=
  by
    obtain ⟨p,d,_⟩ := exists_line ℚ
    exact Euclidean.lower_with ⟨p,d⟩ B on hw hq hs hsmall

end LineLaw

end AtgCheck.Transfer
