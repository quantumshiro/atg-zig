import AtgCheck.TaskTree

/-! Two distinct reads per message bit, including on a self-loop.
The receiving port uses the width of the translated lane. -/
noncomputable section
namespace AtgCheck.Tasks
open Finset
open scoped Classical
variable {P X M T D : Type}

abbrev Lanes (m : ℕ) := Fin (2^m)

def flip {m : ℕ} (d : Lanes m) (x : Lanes m) : Lanes m :=
  ⟨x.val ^^^ d.val,Nat.xor_lt_two_pow x.isLt d.isLt⟩

theorem flip_twice {m : ℕ} (d x : Lanes m) : flip d (flip d x) = x :=
  Fin.ext (Nat.xor_xor_cancel_right _ _)

def translate {m : ℕ} (d : Lanes m) : Lanes m ≃ Lanes m :=
  ⟨flip d,flip d,flip_twice d,flip_twice d⟩

def receive {m : ℕ} (d : Lanes m) (width : Lanes m → ℕ) :
    (Σ i, Fin (width (flip d i))) ≃ (Σ i, Fin (width i)) :=
  Equiv.sigmaCongrLeft (β:=fun i => Fin (width i)) (translate d)

theorem same_width {m : ℕ} (d : Lanes m) (width : Lanes m → ℕ) :
    ∑ i, width (flip d i) = ∑ i, width i := (translate d).sum_comp width

structure Ports (P X M T : Type) where
  owner : P → T
  nodes : P → List Node
  wires : (Σ p, Fin (inputs (nodes p))) ≃ (X ⊕ Bool × M)

namespace Ports
variable (g : Ports P X M T)

/-- Reading the same address twice, or forgetting one, cannot
satisfy this condition. The Bool selects source or destination. -/
theorem once (port : X ⊕ Bool × M) : ∃! loc, g.wires loc = port :=
  ⟨g.wires.symm port,g.wires.apply_symm_apply _,fun _ h => g.wires.injective
    (h.trans (g.wires.apply_symm_apply port).symm)⟩

theorem two (i : M) :
    g.wires.symm (.inr (false,i)) ≠ g.wires.symm (.inr (true,i)) := by
  intro h
  have e := g.wires.symm.injective h
  simp at e

theorem reads [Fintype P] [Fintype X] [Fintype M] :
    ∑ p, inputs (g.nodes p) = Fintype.card X + 2*Fintype.card M := by
  simpa only [Fintype.card_sigma,Fintype.card_fin,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_bool] using Fintype.card_congr g.wires

def deliver (x : X → Bool) (b : M → Bool) (u : X ⊕ Bool × M) :=
  Sum.elim x (fun i => b i.2) u

def packet (x : X → Bool) (b : M → Bool) (p : P) : Key :=
  ⟨g.nodes p,⟨List.ofFn (fun i => deliver x b (g.wires ⟨p,i⟩)),List.length_ofFn⟩⟩

theorem delivered (x : X → Bool) (b : M → Bool) (p : P) (i : Fin (inputs (g.nodes p))) :
    (g.packet x b p).2.val.getD i false = deliver x b (g.wires ⟨p,i⟩) := by
  simp [packet,List.getD,i.isLt]

end Ports
end AtgCheck.Tasks
