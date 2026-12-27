import AtgCheck.TagRouteDrop

/-! Structural constants of the failure test and the descent dose. Numerical precision enters only through the menu power and the final lower bound on word width. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

structure Rules where
  r : ℕ
  b : ℝ
  C : ℝ
  η : ℝ
  ε : ℝ
  h : ℕ
  q : ℕ
  s : ℕ
  α : ℝ

namespace Rules
open Motif
variable {U : Rules} {D : Settings} {w : ℕ}

def density (U : Rules) := Harvest.density U.r U.b U.η

structure Valid (U : Rules) (D : Settings) : Prop where
  cost : 0 < U.b
  tree : 1 ≤ U.C
  threshold : 0 < U.η
  small : 0 < U.ε
  ticks : 0 < U.h
  quantum : 0 < U.q
  total : U.ε*D.R ≤ U.η/4
  fine : D.R ≤ D.g*U.η/4
  error : 1/(D.g:ℝ)^2 ≤ 1/U.h
  room : U.r ≤ U.s
  area : U.r*U.q ≤ U.s
  rise : U.h*U.b+3 ≤ U.q
  failed : (3*U.r+3)/(U.h:ℝ) ≤ U.ε
  dose : 0 < U.α
  enough : U.s*U.α ≤ D.stop/2*(2*(1/(D.H:ℝ)))*(1/U.h)
  smooth : Pile.curvature D.H (D.stop/2) U.s * U.α ≤ Pile.profit U.density U.h / 2
  drop : D.γ ≤ Pile.profit U.density U.h * U.α/2

structure Plan (U : Rules) (w L H : ℕ) where
  m : ℕ
  books : Picture.Ready U.h U.q U.s m L H U.C (Codes.fee U.C U.h)
  broad : 2*(U.q:ℝ)*m ≤ U.α*w

variable {L H : ℕ}

lemma Valid.positive (v : U.Valid D) : 0 < U.density :=
  Harvest.density_pos _ v.cost v.threshold

def Plan.copies (R : U.Plan w L H) := ⌊U.α*w/(U.q*R.m)⌋₊
def Plan.used (R : U.Plan w L H) := U.q*R.m*R.copies

lemma Plan.bounds (R : U.Plan w L H) (v : U.Valid D) :
    U.α*w/2 ≤ (R.used:ℝ) ∧ (R.used:ℝ) ≤ U.α*w := by
  have p := v.dose
  have q := v.quantum
  have k := R.books.power
  have b : 0 < (U.q*R.m:ℝ) := by positivity
  have a := Nat.floor_le (show 0 ≤ U.α*w/(U.q*R.m:ℝ) by positivity)
  have d := Nat.lt_floor_add_one (U.α*w/(U.q*R.m:ℝ))
  rw [le_div_iff₀ b] at a
  rw [div_lt_iff₀ b] at d
  rw [used,copies,Nat.cast_mul,Nat.cast_mul]
  constructor <;> linarith only [a,d,R.broad]

lemma eventual (U : Rules) (L H : ℕ) (c : 1 ≤ U.C) (h : 0 < U.h) (a : 0 < U.α) :
    ∃ m : ℕ, ∀ᶠ w : ℕ in atTop, ∃ R : U.Plan w L H, R.m = m := by
  obtain ⟨m,b⟩ := (Picture.ready U.q U.s L H c h).exists
  refine ⟨m,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*(U.q:ℝ)*m/U.α))] with w d
  exact ⟨⟨m,b,by rw [mul_comm U.α]; exact (div_le_iff₀ a).mp d⟩,rfl⟩

end Rules

end AtgCheck.TagRoute
