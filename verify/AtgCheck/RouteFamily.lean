import AtgCheck.RouteLimit

/-! §17.2 at arbitrary scales. In particular, s may be J^ε for
any fixed positive ε. The number of output letters, the memory and
all positions can depend on J. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open AtgCheck.Laurent
open scoped Matrix
variable {M N Y R : Type} {w t : ℝ}
open AtgCheck.Circuit
variable {V : Type}
open Asymptotics

def offset (M : ℝ) := 1/(100*M)
def fraction (M : ℝ) := offset M / 100
def fractionB (c : ℝ) := (1-c)/200

lemma constants {M : ℝ} (hM : 1 ≤ M) :
    0 < offset M ∧ offset M ≤ 1/32 ∧ 100 * offset M * M ≤ 1 ∧
      0 < fraction M ∧ 100 * fraction M ≤ offset M := by
  have pos : 0 < M := by linarith
  have h : 0 < offset M := by unfold offset;positivity
  refine ⟨h,?_,?_,div_pos h (by norm_num),?_⟩
  · rw [offset,div_le_iff₀ (by positivity)]
    linarith
  · unfold offset
    field_simp
    norm_num
  unfold fraction
  linarith

structure Plan where
  m : Load
  d : Load
  left : ℕ
  right : ℕ
  A : Cluster (Fin left)
  B : Cluster (Fin right)
  last : ℝ
  shared : ℝ

namespace Plan
variable (F : Plan) {M k c s : ℝ}

def count := F.left + F.right
def target (s : ℝ) := F.A.target F.B (height s F.m.total) F.shared
def length (M s : ℝ) := Route.length F.m F.d (height s F.m.total) (offset M) F.last
def lengthB (s : ℝ) := Route.lengthB F.m F.d (height s F.m.total)
def splitError := discrepancy F.m F.d
def splitErrorB := |F.d.C - F.m.C/2|

structure Fits (s c : ℝ) : Prop where
  memory : 1 ≤ F.m.total
  controllers : F.m.total / s ≤ F.m.D
  auxiliary : F.m.aux ≤ F.m.total / s^2
  outputs : (F.count : ℝ) ≤ s^5
  A : F.A.Fits (1/3) (span s)
  B : F.B.Fits (2/3) (span s)
  payload : F.m.total - c * F.m.D ≤ F.A.weight + F.B.weight
  endpoint : F.m.total - (s^60)⁻¹ ≤ F.shared + F.A.weight + F.B.weight
  capacity : F.A.weight + F.B.weight ≤ F.m.total

structure TwoPhase (M s : ℝ) : Prop extends F.Fits s (fraction M) where
  ratio : F.m.F ≤ M * F.m.D
  early : F.m.E + F.m.F - fraction M * F.m.D ≤ F.A.weight
  lastA : 1/3 ≤ F.last ∧ F.last ≤ 1/3 + span s

structure OnlyB (c s : ℝ) : Prop extends F.Fits s c where
  noE : F.m.E = 0
  noF : F.m.F = 0
  noA : F.left = 0

def Paid (s cost : ℝ) := cost + (((F.count+2 : ℕ) : ℝ) * tax s) ≤ F.target s - gain s

theorem finite_gap (hM : 1 ≤ M) (hs : 3 ≤ s) (big : 1 ≤ fraction M * s)
    (ok : F.TwoPhase M s) (half : F.splitError ≤ fraction M * F.m.D) :
    F.Paid s (F.length M s) := by
  obtain ⟨pos,small,ratio,_,fraction⟩ := constants hM
  have win := window hs big ok.memory ok.controllers ok.auxiliary
  exact gap F.A F.B win pos small ratio fraction ok.lastA.1 ok.lastA.2 half
    ok.ratio ok.early ok.payload ok.A ok.B
    ((sub_le_sub le_rfl (endpoint hs)).trans ok.endpoint) ok.capacity
    (overhead_nat hs _ ok.outputs)

theorem finite_gap_B (hs : 3 ≤ s) (big : 1 ≤ fractionB c * s)
    (ok : F.OnlyB c s) (half : F.splitErrorB ≤ fractionB c * F.m.D) :
    F.Paid s (F.lengthB s) := by
  have win := window hs big ok.memory ok.controllers ok.auxiliary
  have none : F.A.weight = 0 := by
    have : IsEmpty (Fin F.left) :=
      ⟨fun i => Nat.not_lt_zero _ (i.isLt.trans_le ok.noA.le)⟩
    simp [Cluster.weight]
  have pay := ok.payload
  rw [none,zero_add] at pay
  exact gap_B F.A F.B win (c:=c) (by unfold fractionB;linarith) half ok.noE ok.noF
    none pay ok.A ok.B ((sub_le_sub le_rfl (endpoint hs)).trans ok.endpoint)
    ok.capacity (overhead_nat hs _ ok.outputs)

variable {T : Type} {l : Filter T} {p : T → Plan} {scale : T → ℝ}

theorem eventually_gap (hM : 1 ≤ M) (hs : Tendsto scale l atTop)
    (ok : ∀ᶠ t in l, (p t).TwoPhase M (scale t))
    (half : (fun t => (p t).splitError) =o[l] (fun t => (p t).m.D)) :
    ∀ᶠ t in l, (p t).Paid (scale t) ((p t).length M (scale t)) := by
  have hk := (constants hM).2.2.2.1
  filter_upwards [hs.eventually_ge_atTop 3,hs.eventually_ge_atTop (fraction M)⁻¹,
    ok,half.bound hk] with i hi big fit small
  apply (p i).finite_gap hM hi ((inv_le_iff_one_le_mul₀' hk).mp big) fit
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (p i).m.nnD] at small
  exact (le_abs_self _).trans small

theorem eventually_gap_B (hc : c < 1) (hs : Tendsto scale l atTop)
    (ok : ∀ᶠ t in l, (p t).OnlyB c (scale t))
    (half : (fun t => (p t).splitErrorB) =o[l] (fun t => (p t).m.D)) :
    ∀ᶠ t in l, (p t).Paid (scale t) ((p t).lengthB (scale t)) := by
  have hk : 0 < fractionB c := div_pos (by linarith) (by norm_num)
  filter_upwards [hs.eventually_ge_atTop 3,hs.eventually_ge_atTop (fractionB c)⁻¹,
    ok,half.bound hk] with i hi big fit small
  apply (p i).finite_gap_B hi ((inv_le_iff_one_le_mul₀' hk).mp big) fit
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (p i).m.nnD] at small
  exact (le_abs_self _).trans small

end Plan

theorem scales (hε : 0 < ε) : Tendsto (fun j : ℕ => (j : ℝ)^ε) atTop atTop :=
  (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop

end AtgCheck.Route
