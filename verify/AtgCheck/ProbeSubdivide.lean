import AtgCheck.ProbeCompiler
import AtgCheck.ProbeTheorem

/-! Lemma 9.4 of the cited layout paper in the scale-one case required here. The residual factor of 2^g stays in the central stage. The other groups have width exactly four times the block width. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

namespace Subdivision
open Ribbon AtgCheck.Probe.Dyadic
variable {W g : ℕ}

def levels (W : ℕ) := 9*(2^W-1)
def piece (W g : ℕ) := g/(9*2^W)
def colors (W g : ℕ) := 2^piece W g
def extra (W g : ℕ) := 2^(g%(9*2^W))
def bottom (W g : ℕ) := 9 * piece W g
def slack (W : ℕ) := 2*levels W + 9*2^W

lemma count (W : ℕ) : moves (levels W) = stages W := by
  unfold moves levels stages; omega

lemma chunks (W : ℕ) : levels W + 9 = 9*2^W := by
  have : 0 < 2^W := by positivity
  unfold levels;omega

lemma digit (W g : ℕ) : 2^g = span (colors W g) (extra W g) (levels W) := by
  rw [Ribbon.span,colors,extra,piece,chunks,← pow_mul,← pow_add,mul_comm (g / _),
    Nat.mod_add_div]

instance : NeZero (colors W g) := ⟨by unfold colors;positivity⟩

def factory (W g : ℕ) : Compiled Unit (Fin (2^g)) (colors W g) (extra W g) (levels W) :=
  compile _ _ _ _ _ (by rw [Fintype.card_fin,digit W g]) (by unfold extra;positivity)

def fixed (W g : ℕ) := (factory W g).fixed

lemma bounds (W g : ℕ) :
    (fixed W g).Balanced (2^(bottom W g)) (2^(bottom W g+slack W)) := by
  intro j
  obtain ⟨a,b⟩ := (factory W g).width j
  have e : space (colors W g) = 2^bottom W g := by
    rw [space,colors,← pow_mul,bottom,mul_comm]
  rw [e] at a
  refine ⟨a,b.trans ?_⟩
  rw [ceiling,e,extra,show 4=(2:ℕ)^2 by rfl,← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have := Nat.mod_lt g (show 0 < 9*2^W by positivity)
  unfold slack
  omega

lemma digits (W g : ℕ) :
    bottom W g ≤ g/2^W ∧ g/2^W < bottom W g+9 := by
  have h : 0 < 2^W := by positivity
  rw [Nat.le_div_iff_mul_le h,Nat.div_lt_iff_lt_mul h]
  have l := Nat.mod_lt g (show 0 < 9*2^W by positivity)
  have e := Nat.mod_add_div g (9*2^W)
  rw [show bottom W g*2^W = 9*2^W*(g/(9*2^W)) by unfold bottom piece;ring,
    add_mul,show bottom W g*2^W = 9*2^W*(g/(9*2^W)) by unfold bottom piece;ring]
  omega

lemma cost_pos (W : ℕ) : 0 < cost (levels W) := by
  cases levels W <;> rw [cost] <;> omega

lemma bus (W g : ℕ) : (fixed W g).bus = cost (levels W) * 2^g := by
  simpa [fixed] using (factory W g).total

lemma wide (W : ℕ) (b : ℝ) : ∀ᶠ g : ℕ in atTop, b ≤ ((2^bottom W g:ℕ):ℝ) := by
  obtain ⟨r,h⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop ((r+9)*2^W)] with g hg
  have t := (Nat.le_div_iff_mul_le (show 0 < 2^W by positivity)).mpr hg
  have z := (digits W g).2
  have v := Nat.lt_two_pow_self (n:=bottom W g)
  exact h.le.trans (by exact_mod_cast (show r ≤ 2^bottom W g by omega))

end Subdivision

end AtgCheck.Probe
