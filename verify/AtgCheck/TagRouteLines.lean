import AtgCheck.TagRouteDirect

/-! Reconstruct the crossing and scale-t lengths as exact radial, diagonal, horizontal and padding counts. Each unused reserve bit traverses two radii. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Traffic
open Motif
variable {Z : Type} {w m H L j : ℕ} {P : Params} {U : Rules} {D : Settings}
  {q : I → Atom} {p y r : Ledger I} {u v : I → ℕ}

structure Lines where
  radial : ℕ
  diagonal : ℕ
  horizontal : ℕ
  pads : ℕ

namespace Lines
open Bill Station
variable [Fintype Z] {A : Bill (Item n N k) Z} {u : Item n N k → ℕ}

def cross (P : Params) (B : Lines) :=
  P.M*B.radial + Kind.cost P.M .diagonal*B.diagonal
def short (P : Params) (w : ℕ) (B : Lines) :=
  (B.horizontal:ℝ) + padding P w B.pads
def gross (P : Params) (w : ℕ) (B : Lines) := B.cross P + B.short P w

def load (u v : I → ℕ) [Fintype I] := ∑ i, u i * v i
def reserve (Z : Type) [Fintype Z] (b : ℕ) := Fintype.card Z*b
def unused (b : ℕ) (a : Z → ℕ) := axes (fun i => b-a i)

def finish (b : ℕ) (A : Bill (Item n N k) Z) (u : Item n N k → ℕ) : Lines where
  radial := A.wires .radial + 2*(axes A.give + unused b A.draw) + load (A.closed+u) arms
  diagonal := A.wires .diagonal
  horizontal := A.wires .move + load (A.closed+u) moves
  pads := A.pads

lemma returned {u : Z → ℕ} {b : ℕ} (h : ∀ z, u z ≤ b) :
    unused b u + axes u = reserve Z b := by
  rw [unused,Bill.axes,Bill.axes,← sum_add_distrib]
  simp [Nat.sub_add_cancel (h _),reserve]

omit [Fintype Z] in
lemma lengths (P : Params) (a : Kind → ℕ) :
    Bill.length P a =
      P.M*a .radial + Kind.cost P.M .diagonal*a .diagonal + a .move := by
  have e : (univ : Finset Kind) = {.fixed,.move,.radial,.diagonal} := by
    ext i
    cases i <;> simp
  rw [Bill.length,need,e]
  simp [Kind.cost]
  ring

omit [Fintype Z] in
lemma close (P : Params) (u : Item n N k → ℕ) :
    need (Family.top P.atom) u = P.M*load u arms + load u moves := by
  simp only [need,Station.length,load,Nat.cast_sum,Nat.cast_mul,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma physical (P : Params) (w : ℕ) (u : Item n N k → ℕ)
    {b : ℕ} (h : ∀ z, A.draw z ≤ b) :
    (finish b A u).gross P w = A.value P P.atom w + need (Family.top P.atom) u +
      2*P.M*reserve Z b := by
  rw [Bill.value,lengths,← returned h,gross,cross,short]
  simp only [finish,debit,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  have a := close P (A.closed+u)
  rw [Bill.need_join] at a
  linarith only [a]

end Lines
end Traffic

end AtgCheck.TagRoute
