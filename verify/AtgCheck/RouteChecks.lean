import AtgCheck.RouteInstall

/-! Check (17.2)–(17.4) using the sizes of the given labels.
The endpoint upper bound implies the output capacity condition. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open Radix Event AtgCheck.Circuit
variable {K A V : Type}
namespace Bank
variable {B : Bank J K} {r t : ℕ} {P : Drawing}
variable {T : Labels (Letters r t)}
variable [Fintype J] {M : ℝ}

structure Assumptions (B : Bank J K) (A : Type) (T : Labels (Letters r t)) (s c : ℝ) : Prop where
  memory : 1 ≤ (B.memory A).total
  controller : (B.memory A).total / s ≤ (B.memory A).D
  aux : (B.memory A).aux ≤ (B.memory A).total / s^2
  outputs : ((r+t:ℕ):ℝ) ≤ s^5
  first : Spaced s (1/3) (firstDates T)
  second : Spaced s (2/3) (lastDates T)
  payload : (B.memory A).total - c * (B.memory A).D ≤
    (cluster T Sum.inl).weight + (cluster T Sum.inr).weight
  low : (B.memory A).total - (s^60)⁻¹ ≤ bits T.Endpoint
  high : bits T.Endpoint ≤ (B.memory A).total

structure Both (B : Bank J K) (A : Type) (T : Labels (Letters r t)) (M s : ℝ) : Prop
    extends B.Assumptions A T s (fraction M) where
  ratio : (B.memory A).F ≤ M * (B.memory A).D
  early : (B.memory A).E + (B.memory A).F - fraction M * (B.memory A).D ≤
    (cluster T Sum.inl).weight

structure Alone (B : Bank J K) (A : Type) (T : Labels (Letters r t)) (c s : ℝ) : Prop
    extends B.Assumptions A T s c where
  noE : (B.memory A).E = 0
  noF : (B.memory A).F = 0
  noA : r = 0

lemma Assumptions.fits (ok : B.Assumptions A T s c) (hs : 3 ≤ s) : (B.plan A T).Fits s c := by
  have w := (B.formats A T).weight
  refine ⟨ok.memory,ok.controller,ok.aux,ok.outputs,
    fun _ => ok.first.interval hs _,fun _ => ok.second.interval hs _,ok.payload,
    ok.low.trans_eq w,?_⟩
  have sum := w.symm.trans_le ok.high
  have nn : 0 ≤ (B.plan A T).shared := bits_nonneg _
  exact le_trans (by rw [add_assoc];exact le_add_of_nonneg_left nn) sum

lemma Both.valid (ok : B.Both A T M s) (hs : 3 ≤ s) : (B.plan A T).TwoPhase M s :=
  ⟨ok.fits hs,ok.ratio,ok.early,ok.first.bounds hs⟩

lemma Alone.valid (ok : B.Alone A T c s) (hs : 3 ≤ s) : (B.plan A T).OnlyB c s :=
  ⟨ok.fits hs,ok.noE,ok.noF,ok.noA⟩

def Assumptions.draw (ok : B.Assumptions A T s c) (hs : 3 ≤ s)
    (hM : 1 ≤ M) (single : Bool) : Drawing :=
  ⟨height s (B.memory A).total,offset M,(B.plan A T).last,single,
    (constants hM).1.le,(constants hM).2.1,(ok.first.bounds hs).1,
    (ok.first.bounds hs).2.trans (add_le_add le_rfl (hierarchy hs).2.2.2.2)⟩

lemma Both.chart (ok : B.Both A T M s) (hs : 3 ≤ s) (hM : 1 ≤ M)
    (big : 1 ≤ fraction M * s) : Chart T (ok.draw hs hM false) s :=
  ⟨hs,ok.outputs,ok.first,ok.second,ok.first.before_end hs,
    fun _ => between_reset hM hs big,fun h => by cases h⟩

lemma Alone.chart (ok : B.Alone A T c s) (hs : 3 ≤ s) :
    Chart T (ok.draw hs (M:=1) le_rfl true) s :=
  ⟨hs,ok.outputs,ok.first,ok.second,ok.first.before_end hs,
    (fun h => by cases h),fun _ => ok.noA⟩

def loss (J : Type) [Fintype J] (j a e p : ℕ) :=
  ((Fintype.card J:ℝ)+2) * ((2*p+3/2*radices a e) * Real.logb 2 j)

theorem Regular.loss_bound {j a e p : ℕ} (reg : B.Regular s j a e p) (T : Labels (Letters r t))
    (A : Type) : (B.plan A T).splitError ≤ loss J j a e p := by
  have pos : 0 < j := Nat.cast_pos (α:=ℝ) |>.mp (by linarith [reg.size])
  exact B.discrepancy_log A pos reg.control reg.follow

lemma error_B (F : Plan) : F.splitErrorB ≤ F.splitError := by
  unfold Plan.splitErrorB Plan.splitError discrepancy
  exact ((le_add_of_nonneg_right (abs_nonneg _)).trans
    (le_add_of_nonneg_right (abs_nonneg _))).trans (le_add_of_nonneg_right (abs_nonneg _))

end Bank
end AtgCheck.Route
