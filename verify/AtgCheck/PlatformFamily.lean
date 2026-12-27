import AtgCheck.PlatformJoint
import AtgCheck.PlatformRemainder

/-! Fix the board and both coefficient encodings from the scale.
The gap selects the common kit. The two archives have the same
state type and size but different interpretations of the digits. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Platform.Rig
open OAI.NumberTheory.Transcendence TensorRate TensorRate.Copy
open OAI.NumberTheory.HeckeWeil.Flats hiding Point
open StageDescent StageDescent.Series Filter
open AtgCheck.Probe AtgCheck.Probe.Dyadic Subdivision
open AtgCheck.TagRoute.Hardware
open scoped Classical

variable (b : Budget)

def axes (n : ℕ) (j : Fin (b.E n)) : Euc.Space b.k :=
  EuclideanSpace.single ⟨j.val % b.k,Nat.mod_lt _ b.dimension⟩ 1

theorem norm (n : ℕ) (j : Fin (b.E n)) : ‖axes b n j‖ = 1 := by simp [axes]

def rate : Rate := Rate.choose b.a b.ε (by linarith [b.pos,b.spare]) b.pos

def config {W : ℕ} (hw : 13 ≤ (rate b).κ*W) : Config (rate b) where
  A := b.A
  w := W
  b := 0
  C := 1
  c := 5002
  inc := 0
  L := 1
  d _ := 0
  hardware _ := 2
  pos := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hw; linarith
  growth := hw
  prec := by decide
  data := by simpa using Slow.const J 0
  cost := Slow.const N 2

variable [NeZero b.k] {W l : ℕ} [NeZero l] {P : Params} {K : Kit P b.k W l}

def Separate (hw : 13 ≤ (rate b).κ*W) (g : Geometry) (C : ClockFor K)
    (L H m j z n : ℕ) : Prop :=
  let a := store (axes b n) (norm b n) (fun _ => 0)
  let t := lifted (axes b n) (norm b n) (fun _ => 0)
  let c := config b hw
  Ready b n ∧ c.Valid n ∧ Covers C (rate b).κ L H m n ∧
  Dispatch.Chip a.board ∧ a.Sources c g j C L H m ∧ a.Supply c g j C L H m ∧
  ¬ a.Targets c j z ∧ t.Targets c j z ∧
  (∀ i, a.Fits c j z (some i) ∧ t.Fits c j z (some i))

theorem family (hw : 13 ≤ (rate b).κ*W) (g : Geometry) (C : ClockFor K) (L H m j z : ℕ)
    (route : ∀ᶠ n in atTop, Covers C (rate b).κ L H m n) :
    ∀ᶠ n in atTop, Separate b hw g C L H m j z n := by
  let c := config b hw
  let D : ℕ → ℕ := fun _ => 0
  have small : (rate b).κ ≤ 1 :=
    (min_le_right (b.a/20) (b.ε/16)).trans (by linarith [b.tail])
  have slow : Slow J (fun n => D n) := by simpa [D] using Slow.const J 0
  have src := sources (k:=b.k) (c:=c) (b:=b) g C L H m D rfl small
    (by change 0 < 1; decide) (Eventually.of_forall fun _ => le_rfl)
  filter_upwards [eventual b,c.ready,route,src,blocked (k:=b.k) (b:=b) (c:=c)
    (D:=D) rfl z slow,targets (k:=b.k) (b:=b) D c,fit (k:=b.k) (b:=b) (c:=c) rfl z]
    with n ready valid routed s no t f
  have a := s (axes b n) (norm b n) j
  have fits := f (axes b n) (norm b n) D j
  exact ⟨ready,valid,routed,chip _ _ ready,a,Platform.supply _ a,
    (no (axes b n) (norm b n) j).2.2,t _ _ j z,
    fun i => ⟨fits i,⟨(fits i).size,(fits i).switches,(fits i).broadcast⟩⟩⟩

omit [NeZero l] in
theorem from_gap {bits : ℕ} (gap : AtgCheck.Mesh.Gap (b.k+1) bits)
    (p₀ : ℚ) (hp : 1 < p₀) (minW : ℕ) (g : Geometry) (z : ℕ) :
    ∃ (W : ℕ) (hw : 13 ≤ (rate b).κ*W), minW ≤ W ∧
      ∀ᶠ M : ℕ in atTop, ∃ P : Params,
        P.W = W ∧ P.t = 1/(2:ℝ)^W ∧ P.p₀ = p₀ ∧ P.M = M ∧
        ∃ (K : Kit P b.k W (length b.k W)) (C : ClockFor K), ∀ L H,
          ∃ m j : ℕ, (b.A:ℝ) < j*(rate b).drop ∧
            ∀ᶠ n in atTop, Separate b hw g C L H m j z n := by
  obtain ⟨W,mn,hw,_,all⟩ := scales gap p₀ hp (rate b).pos minW
  obtain ⟨j,count⟩ := (rate b).rounds b.A
  refine ⟨W,hw,mn,?_⟩
  filter_upwards [all] with M hM
  obtain ⟨P,e,t,f,h,K,C,works⟩ := hM
  refine ⟨P,e,t,f,h,K,C,fun L H => ?_⟩
  obtain ⟨m,route⟩ := works L H
  exact ⟨m,j,count,family b hw g C L H m j z route⟩

end AtgCheck.Feedback.Bridge.Platform.Rig
