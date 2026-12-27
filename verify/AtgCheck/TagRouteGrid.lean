import AtgCheck.TagRouteUniform

/-! The g⁻² rounding table has exactly wH²+1 entries per scalar problem. Each entry records a rounded optimizer and the exact maximum. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Mesh
variable {m g w j : ℕ} {q : I → Atom} {x : I → ℝ} {bits : I → ℕ}

def truncate (h : ℕ) (x : ℝ) := ⌊x*h⌋₊
def atGrid (h : ℕ) (x : ℝ) := (truncate h x : ℝ)/h

lemma nn (h : ℕ) (x : ℝ) : 0 ≤ atGrid h x := by unfold atGrid; positivity

lemma lower {x : ℝ} (hx : 0 ≤ x) (hw : 0 < w) : atGrid w x ≤ x := by
  rw [atGrid,div_le_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)

lemma gap (x : ℝ) (hw : 0 < w) : x < atGrid w x + 1/w := by
  rw [atGrid,← add_div,lt_div_iff₀ (by positivity)]
  exact Nat.lt_floor_add_one _

lemma interval {x : ℝ} (hx : 0 ≤ x) (hw : 0 < w) : |x-atGrid w x| ≤ 1/w := by
  rw [abs_of_nonneg (sub_nonneg.mpr (lower hx hw))]
  linarith [gap x hw]

def round (g : ℕ) (x : I → ℝ) := fun i => atGrid (g^2) (x i)

lemma feasible (hx : Family.Box q x) (hg : 0 < g) :
    Family.Box q (round g x) :=
  fun i => ⟨nn ..,(lower (hx i).1 (by positivity)).trans (hx i).2⟩

lemma accuracy (hx : Family.Box q x) (hg : 0 < g) (i : I) :
    |x i-round g x i| ≤ 1/(g:ℝ)^2 := by
  rw [← Nat.cast_pow]
  exact interval (hx i).1 (by positivity)


def table (q : Atom) (g w H : ℕ) (s : ℝ) (j : Fin (w*H^2+1)) : ℕ × ℝ :=
  (truncate (g^2) (Peak.point q s (j.val/(w:ℝ))), Peak.conjugate q s (j.val/(w:ℝ)))

def index (w H i : ℕ) : Fin (w*H^2+1) := ⟨min (w*H^2) i,
  Nat.lt_succ_of_le (min_le_left ..)⟩

lemma decode (H i : ℕ) (hw : 0 < w) :
    ((index w H i).val:ℝ)/w = min ((H:ℝ)^2) (i/(w:ℝ)) := by
  simp only [index,Nat.cast_min,Nat.cast_mul,Nat.cast_pow]
  rcases le_total ((w:ℝ)*H^2) i with h|h
  · rw [min_eq_left h,min_eq_left ((le_div_iff₀ (by positivity)).mpr
      (by rwa [mul_comm]))]
    field_simp
  rw [min_eq_right h,min_eq_right ((div_le_iff₀ (by positivity)).mpr
    (by rwa [mul_comm]))]

lemma lookup (q : Atom) (g H i : ℕ) (s : ℝ) (hw : 0 < w) :
    let z := min ((H:ℝ)^2) (i/(w:ℝ))
    let out := table q g w H s (index w H i)
    (out.1:ℝ)/g^2 = atGrid (g^2) (Peak.point q s z) ∧ out.2 = Peak.conjugate q s z := by
  simp only [table,decode H i hw,atGrid,Nat.cast_pow,and_self]

end Mesh

end AtgCheck.TagRoute
