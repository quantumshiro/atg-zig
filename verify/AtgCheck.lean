import AtgCheck.S16Obstruction
import AtgCheck.CircuitPolynomial
import AtgCheck.AppPacked
import AtgCheck.RouteCertificate
import AtgCheck.PortSizes
import AtgCheck.S16Modular
import AtgCheck.AppBlockLimit
import AtgCheck.Dosage
import AtgCheck.LoadTail
import AtgCheck.RoutePass
import AtgCheck.AppSpan
import AtgCheck.PackedBias
import AtgCheck.AppCone
import AtgCheck.S16ArchSpecialize
import AtgCheck.RouteExecution
import AtgCheck.CosetMean
import AtgCheck.RouteFinite
import AtgCheck.AppPairPrice
import AtgCheck.AppScoredZonotope
import AtgCheck.Displace
import AtgCheck.S16PrimeObstruction
import AtgCheck.S16PrimeSpecialize
import AtgCheck.AppLogistic
import AtgCheck.RouteComplexity
import AtgCheck.PaddedWires
import AtgCheck.ReplicaLoad
import AtgCheck.S16Theorem
import AtgCheck.RouteReplay
import AtgCheck.AppScoredRates
import AtgCheck.RepackBound
import AtgCheck.AppScoredMinkowski
import AtgCheck.AppScoredBits
import AtgCheck.AppScoredMixture
import AtgCheck.HalfTrace
import AtgCheck.AppScoredGreedy
import AtgCheck.StageDescentSplice
import AtgCheck.AppScoredBodyConfidence
import AtgCheck.StageDescentBenes
import AtgCheck.RoundLimits
import AtgCheck.AppScoredLineBasis
import AtgCheck.ProbeTheorem
import AtgCheck.StageDescent
import AtgCheck.PlaneGap
import AtgCheck.TaskTree
import AtgCheck.FeedbackExecute
import AtgCheck.ProbeBuilt
import AtgCheck.ProbeStrings
import AtgCheck.TaskReplicas
import AtgCheck.ProbeAlgorithm
import AtgCheck.FeedbackTransfer
import AtgCheck.ZigCore
import AtgCheck.TaskRelay
import AtgCheck.ReportInteger
import AtgCheck.ProbeReplay
import AtgCheck.Feedback
import AtgCheck.HistogramSummary
import AtgCheck.TaskContract
import AtgCheck.TagRouteLength
import AtgCheck.TagRouteMove
import AtgCheck.TagSize
import AtgCheck.TagRouteControl
import AtgCheck.PacketBuilt
import AtgCheck.TagRouteLayer
import AtgCheck.IslandReduction
import AtgCheck.TagRouteWiring
import AtgCheck.TaskTruth
import AtgCheck.TagRouteRam
import AtgCheck.MotifPin
import AtgCheck.TagRouteFees
import AtgCheck.TagRouteCatalyst
import AtgCheck.FusionRouting
import AtgCheck.IslandRam
import AtgCheck.TerminalFusion
import AtgCheck.TagRouteAccounts
import AtgCheck.TagRouteEndpoints
import AtgCheck.RegularValence
import AtgCheck.SourceRelay
import AtgCheck.TagRouteLiveProgram
import AtgCheck.FeedbackBridgeLoaded
import AtgCheck.TagRoutePrepared
import AtgCheck.LiftContraction
import AtgCheck.TagRouteGaps
import AtgCheck.ChainExecution
import AtgCheck.ChainSearch
import AtgCheck.ChainFreeze
import AtgCheck.FeedbackBridgeSupport
import AtgCheck.FeedbackBridgeInduction
import AtgCheck.FeedbackBridgePins
import AtgCheck.PlatformCompile
import AtgCheck.PlatformWitness
import AtgCheck.PlatformBoundary
import AtgCheck.PlatformRails
import AtgCheck.PlatformFamily
import AtgCheck.PlatformMount
import AtgCheck.PlatformDigit
import AtgCheck.PlatformCover
import AtgCheck.PlatformCompatible
import AtgCheck.TwoBanks
import AtgCheck.ColumnStable
import AtgCheck.BinaryRows
import AtgCheck.RailBarrier
import AtgCheck.ShrinkBound
import AtgCheck.PortFields
import AtgCheck.CertifiedSpeed
import AtgCheck.SubstitutionDigits
import AtgCheck.WireSums
import AtgCheck.Coordinate
import AtgCheck.OptimalFlux
import AtgCheck.Moves
import AtgCheck.HighRounding
import AtgCheck.Lifting
import AtgCheck.WirePlan
import AtgCheck.TemplateProduct
import AtgCheck.Solid
import AtgCheck.CubeGap
import AtgCheck.Spectral
import AtgCheck.EvenRadix
import AtgCheck.Flatten
import AtgCheck.SpatialLaws
import OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Occupation
import OAI.NumberTheory.Transcendence.TensorRate.Copy.Correlation
import OAI.NumberTheory.Transcendence.TensorRate.MinimalPrice
import AtgCheck.Width
import AtgCheck.PerCopy
import AtgCheck.DirectCopies
import AtgCheck.Gram
import AtgCheck.Certified
import AtgCheck.Flats
import AtgCheck.Hilbert
import AtgCheck.Modular
import AtgCheck.Compression
import AtgCheck.Existence
import AtgCheck.Replay
import AtgCheck.Transfer
import AtgCheck.Published
import AtgCheck.Audit
import AtgCheck.Trim
import AtgCheck.Copy
import AtgCheck.S16Covering
import AtgCheck.S16Perturb
import AtgCheck.S16Minors
import AtgCheck.AppChambers
import AtgCheck.AppFork
import AtgCheck.AppCharacters
import AtgCheck.AppEndpoint
import AtgCheck.ReadableBlocks
import AtgCheck.BundleCut
import AtgCheck.Minor
import AtgCheck.Finite
import Mathlib.Data.ZMod.Basic
import OAI.NumberTheory.Transcendence.Tensor.Flat.Profile
import OAI.NumberTheory.Transcendence.Tensor.Robust.Table
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Defs
import OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.GaussianWidth
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Kirsz
import OAI.NumberTheory.Transcendence.Tensor.Robust.Spec
import OAI.NumberTheory.Transcendence.TensorRate.MeanWidth
import Mathlib.Tactic.FinCases

/-! Small executable checks for the ATG library.
The bridge lemmas use OpenAI's definitions, including noncomputable ones.
Closed data generated by Zig are checked separately against these lemmas. -/
namespace AtgCheck
open OAI.NumberTheory.Transcendence
open Tensor
open scoped BigOperators

def agree {n : ℕ} (x : Fin n → ℕ) : ℤ :=
  if ∀ i j, x i = x j then 1 else 0

theorem agree_eq_shared {n : ℕ} (x : Fin n → ℕ) :
    agree x = shared (Fin n) ℕ ℤ x := by
  by_cases h : ∀ i j, x i = x j <;> simp [agree, shared, h]

theorem agree_prod {ι : Type} [Fintype ι] {n : ι → ℕ}
    (x : ∀ i, Fin (n i) → ℕ) :
    (∏ i, agree (x i)) = tpi (fun i => shared (Fin (n i)) ℕ ℤ) x := by
  simp only [agree_eq_shared, tpi_apply]

/-- Grouping two legs of a label gives the wire in the OpenAI development. -/
theorem agree_wire (x y : ℕ) : agree ![x,y] = wire ℕ ℤ (x,y) := by
  by_cases h : x = y
  · subst y
    simp [agree, wire, Fin.forall_fin_two]
  · simp [agree, wire, Fin.forall_fin_two, h]

theorem scaled_wire (v : Flat.Profile) (hv : v.Tight) (a b : Plane)
    (I : Type) [Finite I] [Nonempty I] :
    v.ρ (Layout.wire a b I) (wire I ℂ) =
      (2 : ℝ) ^ (dist a b * bits I) := by
  rw [v.wire_eq, hv a b]

open scoped Classical in
theorem target_binary (t : Flat.Target) (x : t.Index) :
    t.Y x = 0 ∨ t.Y x = 1 := t.Y_entry x

/-- A finite certificate for the rank of a cut. The first equation handles
repeated and all-zero rows. The second selects one identity block. -/
theorem rank_certificate {R C : Type} [Fintype C] {r : ℕ}
    (X : Matrix R C ℚ) (U : Matrix R (Fin r) ℚ) (V : Matrix (Fin r) C ℚ)
    (rows : Fin r → R) (cols : Fin r → C)
    (fac : X = U * V) (minor : X.submatrix rows cols = 1) : X.rank = r := by
  apply le_antisymm
  · rw [fac]
    exact (Matrix.rank_mul_le_left _ _).trans (by simpa using U.rank_le_card_width)
  · have h := X.rank_submatrix_le rows cols
    rwa [minor, Matrix.rank_one, Fintype.card_fin] at h

/-- A wire is the identity over any field. -/
theorem wire_rank {K : Type} [Field K] (r : ℕ) :
    (Matrix.of fun i j : Fin r => wire (Fin r) K (i,j)).rank = r := by
  have h : (Matrix.of fun i j : Fin r => wire (Fin r) K (i,j)) = 1 := by
    ext i j
    simp [wire, Matrix.one_apply]
  rw [h, Matrix.rank_one, Fintype.card_fin]

/-- Verify the exponent bookkeeping used by the signed-dyadic backend. -/
theorem product_divisible (a b d e : ℤ) :
    Robust.DivBy (((2 : ℂ) ^ d * a) * (2 ^ e * b)) (d + e) :=
  Robust.DivBy.mul ⟨a, rfl⟩ ⟨b, rfl⟩

open TensorRate

theorem hull_width (s : Finset Plane) :
    PeriodRelations.TensorCost.Δ s = W s :=
  PeriodRelations.TensorCost.Sweep.formula s

theorem metric_results : WireGeometry.MetricResults :=
  WireGeometry.MetricResults.assemblyStep

theorem triple_cost (a b c : Plane) (n : ℕ) :
    IsTarget ((Layout.triple a b c Bool).pow n)
      (tpow (triple Bool ℂ) n) (perim3 a b c * n) := by
  have h := (IsTarget.triple a b c Bool).pow n
  simpa [bits, Nat.card_eq_fintype_card, Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)] using h

open scoped Classical in
theorem triangle_width (a b c : Plane) :
    W {a,b,c} = perim3 a b c := by
  exact W_triangle a b c

end AtgCheck

namespace AtgCheck
open OAI.NumberTheory.Transcendence
open Tensor
open scoped Classical

/-- Reduce exact planar distances to integer arithmetic for certificate checks. -/
theorem plane_dist (x y u v : ℤ) (d : ℕ)
    (h : (x-u)^2 + (y-v)^2 = (d:ℤ)^2) :
    dist (!₂[(x:ℝ),y] : Plane) !₂[(u:ℝ),v] = d := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  change Real.sqrt (((x:ℝ)-u)^2 + ((y:ℝ)-v)^2) = d
  rw [show ((x:ℝ)-u)^2 + ((y:ℝ)-v)^2 = (d:ℝ)^2 by exact_mod_cast h]
  exact Real.sqrt_sq (by positivity)

theorem triangle_integer (x₁ y₁ x₂ y₂ x₃ y₃ : ℤ) (a b c twice : ℕ)
    (ha : (x₁-x₂)^2 + (y₁-y₂)^2 = (a:ℤ)^2)
    (hb : (x₂-x₃)^2 + (y₂-y₃)^2 = (b:ℤ)^2)
    (hc : (x₃-x₁)^2 + (y₃-y₁)^2 = (c:ℤ)^2)
    (he : a + b + c = twice) :
    2 * PeriodRelations.TensorCost.Δ {(!₂[(x₁:ℝ),y₁] : Plane), !₂[(x₂:ℝ),y₂], !₂[(x₃:ℝ),y₃]} =
      twice := by
  rw [hull_width, triangle_width, perim3, plane_dist _ _ _ _ a ha, plane_dist _ _ _ _ b hb,
    plane_dist _ _ _ _ c hc, ← he]
  push_cast
  ring

/-- Connect an exact distance certificate to every published flat test. -/
theorem binary_price_twice (S : Finset Plane) (h : S.Nonempty) (twice : ℕ)
    (hw : 2 * PeriodRelations.TensorCost.Δ S = twice)
    (v : SensorTwo.FlatTest) :
    2 * Real.logb 2 (v.ρ (oneLabel S h).layout (fun x => (oneLabel S h).Y x)) = twice := by
  rw [one_label_price]
  exact hw

end AtgCheck

namespace AtgCheck

/-- The integral zero-norm-error case of the rank bound. A coordinate
identity block modulo 2 forces at least this much characteristic-zero rank.
The rest of the matrix and the sizes of the even corrections are arbitrary. -/
theorem integral_cut {R C : Type} [Fintype C] {r : ℕ} (X : Matrix R C ℤ)
    (rows : Fin r → R) (cols : Fin r → C)
    (h : ∀ i j, (X (rows i) (cols j) : ZMod 2) = if i = j then 1 else 0) :
    r ≤ (X.map (Int.castRingHom ℚ)).rank := by
  let B := X.submatrix rows cols
  have mod2 : B.map (Int.castRingHom (ZMod 2)) = 1 := by
    ext i j
    simpa [B, Matrix.one_apply] using h i j
  have hn : B.det ≠ 0 := by
    intro he
    have he' := (Int.castRingHom (ZMod 2)).map_det B
    rw [he, map_zero] at he'
    change 0 = (B.map (Int.castRingHom (ZMod 2))).det at he'
    rw [mod2, Matrix.det_one] at he'
    exact zero_ne_one he'
  have hq : (B.map (Int.castRingHom ℚ)).det ≠ 0 := by
    change (B.map fun z => (z:ℚ)).det ≠ 0
    rw [← Int.cast_det]
    exact_mod_cast hn
  have hle := (X.map (Int.castRingHom ℚ)).rank_submatrix_le rows cols
  change (B.map (Int.castRingHom ℚ)).rank ≤ _ at hle
  rwa [Matrix.rank_of_det_ne_zero hq, Fintype.card_fin] at hle

end AtgCheck

namespace AtgCheck

/- The power labels in §17.3 use integers, including negative counters. -/
def gamma (l v z shift : ℤ) : ℤ := -2 * v * z + l * v^2 + shift

theorem read_exponent (l v z j shift : ℤ) :
    j^2 + gamma (l+1) v (z+j) shift - gamma l v z shift = (j-v)^2 := by
  unfold gamma
  ring

theorem read_survives (l v z j shift : ℤ) :
    j^2 + gamma (l+1) v (z+j) shift - gamma l v z shift = 0 ↔ j = v := by
  rw [read_exponent]
  simp [sub_eq_zero]

theorem reset_exponent (u v r d : ℤ) :
    -2*d*(u+r) + gamma 0 v u 0 - gamma 0 (v+d) (u+r) (2*v*r) = 0 := by
  unfold gamma
  ring

theorem repair_identity {n : ℕ} (D A K P : Matrix (Fin n) (Fin n) ℂ) :
    D + (K + (A-D)*P) = D * (1-P) + A*P + K := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  abel

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
theorem repair_rank {n : ℕ} (D A K P : Matrix (Fin n) (Fin n) ℂ) :
    (K + (A-D)*P).rank ≤ K.rank + P.rank := by
  apply le_trans (b := K.rank + ((A-D)*P).rank)
  · unfold Matrix.rank
    rw [Matrix.mulVecLin_add]
    have hr := LinearMap.range_add_le K.mulVecLin ((A-D)*P).mulVecLin
    exact (Submodule.finrank_mono hr).trans
      (Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range K.mulVecLin)
        (LinearMap.range ((A-D)*P).mulVecLin))
  · exact Nat.add_le_add_left (Matrix.rank_mul_le_right _ _) _

theorem correction_rank {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℂ)
    (V : Matrix (Fin r) (Fin n) ℂ) : (U*V).rank ≤ r := by
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using U.rank_le_card_width)

def quadraticMatrix (d a b : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := !![a,d*b;b,a]

theorem quadratic_product (d a b c e : ℚ) :
    quadraticMatrix d a b * quadraticMatrix d c e =
      quadraticMatrix d (a*c+d*b*e) (a*e+b*c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quadraticMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem quadratic_trace (d a b : ℚ) : (quadraticMatrix d a b).trace = 2*a := by
  simp [quadraticMatrix, Matrix.trace, Fin.sum_univ_two]
  ring

theorem quadratic_norm (d a b : ℚ) : (quadraticMatrix d a b).det = a^2 - d*b^2 := by
  simp [quadraticMatrix, Matrix.det_fin_two]
  ring
end AtgCheck
