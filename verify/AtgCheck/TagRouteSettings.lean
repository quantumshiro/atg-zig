import AtgCheck.TagRouteInstall

/-! A single choice of structural parameters for all three phases. The grid and bit width are the only height-dependent fields. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

structure Settings where
  H : ℕ
  m : ℕ
  L : ℕ
  g : ℕ
  w : ℕ
  R : ℝ
  δ : ℝ
  γ : ℝ

namespace Settings
open Tests
variable [NeZero l] {P : Params} {D : Settings} {A : Layout P.M n N k l}

def stop (D : Settings) := 1/((D.H:ℝ)^4+1)

lemma pos (D : Settings) : 0 < D.stop := by unfold stop; positivity

lemma unit (D : Settings) : D.stop ≤ 1 := by
  unfold stop
  rw [div_le_one (by positivity)]
  linarith [pow_nonneg (Nat.cast_nonneg D.H : (0:ℝ) ≤ D.H) 4]

lemma last (D : Settings) : D.stop*(D.H:ℝ)^4 < 1 := by
  rw [stop,one_div,inv_mul_eq_div,div_lt_one (by positivity)]
  linarith

structure Good (D : Settings) (A : Layout P.M n N k l) : Prop where
  ready : P.Ready k N l D.δ
  spare : P.Spare l A.board k
  roots : (Fintype.card A.Root:ℝ) ≤ n*D.R
  reg : Box.Regular (P.atom : Item n N k → Atom) n D.H
  grid : 0 < D.g
  excess : (D.H:ℝ)^3*(1/(D.g:ℝ)^2) ≤ 1/4
  precision : (D.H:ℝ)^3*(1/(D.g:ℝ)^2) ≤ slack P k N l
  tolerance : D.R*(1/(D.g:ℝ)^2) ≤ post P k N l D.δ
  mesh : Mesh.Safe D.H (D.stop/2) (slack P k N l/2) D.m D.w
  decrease : 0 < D.γ
  margin : D.γ ≤ slack P k N l/2
  fuel : 4*(D.H:ℝ)^4 ≤ D.L*D.γ
  integral : Penalty.earned P 1 ≤ 1

lemma Good.outer (h : D.Good A) : Mesh.Safe D.H (D.stop/2) (1/2) D.m D.w := by
  refine ⟨h.mesh.steps,h.mesh.width,h.mesh.error.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (min_le_left ..) (by norm_num)) (by positivity)

lemma Good.cap (h : D.Good A) : 1 ≤ D.H^2 := by
  exact_mod_cast one_le_pow₀ (n:=2) h.reg.one

lemma Good.end_cost (h : D.Good A) :
    D.stop*Family.value (P.atom : Item n N k → Atom) n (Family.top P.atom) < 1 := by
  exact (mul_le_mul_of_nonneg_left (h.reg.cost (x:=Family.top P.atom)
    (fun i => ⟨(P.atom i).length,le_rfl⟩)) D.pos.le).trans_lt D.last

lemma Good.end_score (h : D.Good A) (p : Ledger (Item n N k)) :
    p.finish P.atom n D.w < p.score P.atom n D.w D.stop + 1 :=
  (Ledger.finish_le D.pos p).trans_lt (add_lt_add_right h.end_cost _)

end Settings

end AtgCheck.TagRoute
