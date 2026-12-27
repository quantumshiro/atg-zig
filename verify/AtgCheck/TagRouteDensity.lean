import AtgCheck.TagRouteHarvest

/-! A failed integer aggregate test forces a positive density of disjoint roots. Each root contributes just one ceiling, so the total quantization cost is independent of overlap. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Harvest
local instance : Laws := Laws.hwAssembled
variable [Fintype J] (F : J → Finset X) (A : J → Scope I) {y : I → ℝ} {R : ℝ} {r g : ℕ}

def failed (A : J → Scope I) (y : I → ℝ) (ε : ℝ) :=
  univ.filter (fun j => ε < (A j).test y)

def select (y : I → ℝ) (ε : ℝ) := scan F (failed A y ε).toList

lemma failing {j : J} (h : j ∈ select F A y ε) : ε < (A j).test y :=
  (mem_filter.mp (mem_toList.mp (picked F _ j h))).2

lemma estimate (u : ∀ j, (A j).test y ≤ b) (p : 0 ≤ ε) :
    Survey.total A y ≤ Fintype.card J*ε + (failed A y ε).card*b := by
  have d (j : J) : (A j).test y ≤ ε + if ε < (A j).test y then b else 0 := by
    split
    · exact (u _).trans (le_add_of_nonneg_left p)
    next h => simpa using le_of_not_gt h
  simpa only [Survey.total,failed,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← sum_filter] using sum_le_sum (s:=univ) (fun i _ => d i)

lemma rounded (g : ℕ) (y : I → ℝ) :
    Settings.scoreTest g A y ≤ g*Survey.total A y + Fintype.card J := by
  have d (j : J) : (↑⌈g*(A j).test y⌉₊:ℝ) ≤ g*(A j).test y + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) ((A j).nn y))).le
  rw [Settings.scoreTest,Nat.cast_sum]
  simpa only [Survey.total,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← mul_sum,mul_one] using sum_le_sum (s:=univ) (fun i _ => d i)

def density (r : ℕ) (b η : ℝ) := η/(2*(1+(r:ℝ)*r)*b)

lemma density_pos (r : ℕ) (u : 0 < b) (v : 0 < η) : 0 < density r b η := by
  unfold density
  positivity

lemma many (size : ∀ j, (F j).card ≤ r) (overlap : ∀ i, (watch F i).card ≤ r)
    (count : (Fintype.card J:ℝ) ≤ n*R) (u : ∀ j, (A j).test y ≤ b)
    (hb : 0 < b) (hg : 0 < g) (p : 0 ≤ ε) (top : ε*R ≤ η/4)
    (fine : R ≤ g*η/4) (high : g*(η*n) < Settings.scoreTest g A y) :
    density r b η * n ≤ (select F A y ε).card := by
  have c := lower F size overlap (failed A y ε)
  have d : ((failed A y ε).card:ℝ) ≤ (select F A y ε).card * (1+(r:ℝ)*r) := by
    exact_mod_cast c
  have a := (rounded A g y).trans
    (add_le_add (mul_le_mul_of_nonneg_left (estimate A u p) (Nat.cast_nonneg _)) count)
  unfold density
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hg)
  linarith only [high.trans_le a,
    mul_le_mul_of_nonneg_left d (show 0 ≤ (g:ℝ)*b by positivity),
    mul_le_mul_of_nonneg_right count (show 0 ≤ (g:ℝ)*ε by positivity),
    mul_le_mul_of_nonneg_right top (show 0 ≤ (g:ℝ)*n by positivity),
    mul_le_mul_of_nonneg_right fine (Nat.cast_nonneg n)]

end Harvest

end AtgCheck.TagRoute
