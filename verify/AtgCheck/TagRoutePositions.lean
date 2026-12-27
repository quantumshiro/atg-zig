import AtgCheck.TagRouteNetwork

/-! Reembed each cell on any real Euclidean unit frame. Horizontal lines collapse, catalyst endpoints are at distance two, and every radial or diagonal bit is covered after dividing by M. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Space
open StageDescent TensorRate TensorRate.Copy
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open AtgCheck.Probe.Grid
variable {C : Type} {M : ℝ} (φ : Euc.Space k →ₗᵢ[ℝ] F) (G : AtgCheck.Probe.Grid C n N)

def spot : AtgCheck.Probe.Layer k → F
  | none => 0
  | some i => φ (dir i)

def cross (M : ℝ) (x y : Site C k) (i : Kind) :=
  if x.2 = y.2 then 0 else i.cost M

lemma horizontal {x y : Site C k} (i : Kind) (e : x.2 = y.2) :
    M * dist (spot φ x.2) (spot φ y.2) = cross M x y i := by simp [cross,e]

lemma link {x y : Site C k} {i : Kind} (e : G.core x y i) :
    M * dist (spot φ x.2) (spot φ y.2) ≤ cross M x y i := by
  by_cases same : x.2 = y.2
  · exact (horizontal φ i same).le
  rw [cross,if_neg same]
  cases i with
  | fixed | move => exact (same e.2).elim
  | radial =>
    obtain ⟨_,a,b⟩ := e
    obtain ⟨v,h⟩ := Option.ne_none_iff_exists'.mp b
    rw [a,h,spot,spot,dist_zero_left,φ.norm_map,unit_dir,mul_one]
    exact le_rfl
  | diagonal =>
    obtain ⟨_,a,b,h,j,t⟩ := e
    rw [h,j,spot,spot,φ.isometry.dist_eq,perp t,Kind.cost,mul_comm]
    exact Int.le_ceil _

lemma catalyst {x y : Site C k} (e : (G.network k).catalyst x y) :
    dist (spot φ x.2) (spot φ y.2) = 2 := by
  obtain ⟨_,i,a,b⟩ := e
  rw [a,b,spot,spot,φ.isometry.dist_eq]
  have h : dir (true,i) = -dir (false,i) := dir_flip (false,i)
  rw [h,dist_comm,dist_eq_norm,sub_neg_eq_add,← two_smul ℝ,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2),unit_dir,mul_one]

end Space

end AtgCheck.TagRoute
