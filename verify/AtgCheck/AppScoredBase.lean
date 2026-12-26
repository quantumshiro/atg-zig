import AtgCheck.AppScoredPrice
import OAI.NumberTheory.Transcendence.TensorRate.BaseChange

/-! Scalar extension commutes with the signed sector, the live
degree test and the whole maximum, preserving the same indexed bases.
This permits ordinary spectral systems over arbitrary fields. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable {F : Type} [Field F] (σ : K →+* F) (v : Columns K I R)

def along : Columns F I R := fun i r => σ (v i r)

lemma phase_along (a : Bit) : σ (phase K a) = phase F a := by
  unfold phase
  split <;> simp

variable [Fintype R] [LinearOrder R] [Fintype I] [LinearOrder I]

omit [LinearOrder I] [Fintype I] in
lemma minor_along (e : R → I) : σ (minor v e).det = (minor (along σ v) e).det :=
  σ.map_det _

omit [Fintype I] in
lemma determinant_along (a : Row I) : σ (determinant v a) = determinant (along σ v) a := by
  unfold determinant
  split <;> simp [oriented,phase_along,minor_along]

lemma sector_along (k : Degree I) (s : Sheet I n) :
    σ (sector (determinant v) k s) = sector (determinant (along σ v)) k s := by
  unfold sector
  split <;> simp [signed,phase_along,determinant_along]

lemma object_along (x : I → E) (n : ℕ) (k : Degree I) :
    Obj.base σ (object (determinant v) x n k) = object (determinant (along σ v)) x n k := by
  change tensorObj _ (σ ∘ (sector (determinant v) k : Sheet I n → K)) = _
  exact congrArg (tensorObj _) (funext (sector_along σ v k))

lemma tables_along (n : ℕ) : tables (determinant (along σ v)) n = tables (determinant v) n := by
  ext b
  simp only [tables,mem_filter,live_iff,← determinant_along,map_ne_zero_iff σ σ.injective]

lemma spans_along : spans (along σ v) ↔ spans v := by
  rw [← spanning,← spanning]
  simp only [Function.ne_iff,Pi.zero_apply,← determinant_along,map_ne_zero_iff σ σ.injective]

omit [LinearOrder I] in
lemma bases_along : bases (along σ v) = bases v := by
  ext e
  simp only [bases,mem_filter,← minor_ne,← minor_along,map_ne_zero_iff σ σ.injective]

variable (r : Rates K E) (b : I → Pos E)

def rated (n : ℕ) (k : Degree I) :=
  Real.log 2 * r (object (determinant v) (fun i => (b i).1) n k) + score (fun i => (b i).2) k

def M (n : ℕ) :=
  if h : (tables (determinant v) n).Nonempty then
    (tables (determinant v) n).sup' h (fun d => rated v r b n (lift d)) else 0

lemma M_along {q : Price F E} (h : PriceLift σ (r : Obj K E → ℝ) q) :
    M v r b = amount (along σ v) q b := by
  funext n
  unfold PriceLift at h
  simp only [M,amount,maximum,value,rated,← h,object_along,tables_along]

end AtgCheck.Scored
