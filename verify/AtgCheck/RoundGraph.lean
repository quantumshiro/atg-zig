import AtgCheck.RoundCut

/-! Convert the exception count of an actual affine placement to the
coefficient used in the multi-round bound. -/
namespace AtgCheck.Halving.Scale
open Filter Finset
open scoped Topology
variable {h j b n m u v l k a x y z c r S N C K L : ℕ}
open Repack Walsh

def incident (d D R : ℕ) := 4*d*D^2*R^2

section
open scoped Classical
variable {H I J V : Type} [Field H] [Fintype H] [Fintype I] [Fintype V]
  {G : Network V} {g : Grid H V} {f : V → Rows H I} {M : J → H →+ Bits I}
  {p : Pick H J} {X : ℝ} {D R : ℕ}

theorem graph_cut (a : Balanced G f M R X D g p) (padding : ℕ) :
    G.length (bad f g.stripe X p) (size H (Bits I)) padding * Fintype.card H ≤
    incident G.d D R * nodes V H I * padding := by
  have e := G.cut_length (bad f g.stripe X p)
    (L:=size H (Bits I)) (B:=padding) (r:=R) (D:=D) 2 a.exceptions
  have b : nodes V H I = Fintype.card V * size H (Bits I) := Nat.mul_assoc ..
  rw [b,incident,show (4:ℕ)=2*2 by decide]
  exact_mod_cast e

end

structure Cut where
  length : ℕ
  positions : ℕ
  lanes : ℕ
  padding : ℕ

def Cut.bounds (v : Cut) (h S A C : ℕ) :=
    v.length*v.lanes ≤ A*v.positions*v.padding ∧
    v.positions*bundle h ≤ C*S ∧
    lower h 49 ≤ v.lanes ∧ v.padding ≤ upper h 252

theorem across (sz : 64≤unit h) (hs : a*C≤power (unit h)) (b : N≤rounds h L)
    (trace : ℕ → Cut) (verified : ∀ i<N, (trace i).bounds h S a C) :
    (∑ i ∈ range N, (trace i).length)*upper h 30 ≤ S := by
  refine cut_width sz hs b _ (fun i => (trace i).lanes) (fun i => (trace i).padding)
    (fun i hi => (verified i hi).2.2.1) (fun i hi => (verified i hi).2.2.2) ?_
  intro i hi
  obtain ⟨cost,num,_⟩ := verified i hi
  apply (Nat.mul_le_mul_right _ cost).trans
  calc
    _ = a*((trace i).positions*bundle h)*(trace i).padding := by ring
    _ ≤ a*(C*S)*(trace i).padding := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ num)
    _ = _ := by ring

end AtgCheck.Halving.Scale
