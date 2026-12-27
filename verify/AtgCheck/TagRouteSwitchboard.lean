import AtgCheck.TagRouteExpress

/-! The only ordering data needed for one step are the endpoint permutations. This constructs all local sockets, with their budgets and prices, from the board and the transmitted orders. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Kernel
open TensorRate TensorRate.Copy StageDescent Digit Substitution
variable {F Z : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {φ : Euc.Space k →ₗᵢ[ℝ] F} {L : Tensor.Layout F X}
  {m : ℕ} {A B : Cable k} {p : Substitution.Parameters}

variable {T : Tray p} {op : Blocks p}

structure Patch (p : Substitution.Parameters) (A : Cable k) where
  op : Blocks p
  board : Board op A
  next : op.Choice → Cable k
  out (c : op.Choice) (w : Orders board.cut c) : board.Output (next c) w.val

namespace Patch
variable (R : Patch p A) (c : R.op.Choice)

def panel : Panel R.board.cut c (R.next c) where
  gate w := (R.out c w).gate
  correct w i := (R.out c w).run i

def act (q : Table X A.Pins) := R.board.cut.use q

def apply (q : Table X A.Pins) := mul q (R.panel c).table

lemma cut (q : Table X A.Pins) (x : X) :
    (eval q A.delta x:ℚ) = (R.act q).value x := R.board.cut.correct q x

lemma output (q : Table X A.Pins) :
    eval (R.apply c q) (R.next c).delta = (R.act q).after c :=
  R.board.cut.replace q c (R.panel c).realizes

def room (d : ℕ) := ∀ c, ∃ words bits : ℕ,
  Fintype.card (Orders R.board.cut c) ≤ 2^words ∧
  (∀ w, (R.out c w).gate.bits ≤ bits) ∧ words+bits ≤ d

lemma enough {q : Table X A.Pins} (h : mass q n) (a : R.room m) :
    mass (R.apply c q) (n+m) := by
  obtain ⟨j,b,s,d,e⟩ := a c
  have r := h.product ((R.panel c).mass s d)
  exact fun x => (r x).trans (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left e _))

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

def situated (φ : Euc.Space k →ₗᵢ[ℝ] F) := ∀ i, (R.board.forms.row i).situated φ

def covered (φ : Euc.Space k →ₗᵢ[ℝ] F) (u : ℝ) := ∃ (j : ℕ) (a : ℝ),
  Fintype.card (Orders R.board.cut c) ≤ 2^j ∧
  (∀ w, (R.out c w).paid.cost φ ≤ a) ∧ a+2*k*j ≤ u

lemma price [Finite X] {q : Table X A.Pins} (a : Frame.cost (L.prod (A.layout φ)) (value q) t)
    (sites : R.situated φ) (h : R.covered c φ u) :
    Frame.cost (L.prod ((R.next c).layout φ)) (value (R.apply c q)) (t+u) := by
  obtain ⟨j,b,v,d,e⟩ := h
  have r := (R.panel c).price v (fun w => (R.out c w).localGate sites) d
  exact cost a (fun i => (r i).mono e)

end Patch
end Kernel

end AtgCheck.TagRoute
