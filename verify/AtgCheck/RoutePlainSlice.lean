import AtgCheck.RoutePlain

/-! Literal entries of the unrestricted slices, including all
coordinate projectors. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open Radix Event AtgCheck.Circuit
variable {K A V : Type}
open AtgCheck.Laurent
variable {M : Type} {T : Labels I} {H : ℝ}

namespace Plain
variable [Fintype M] [DecidableEq M] (D : Plain M T)

def factor (y : T.String) (i : I) :=
  Matrix.diagonal (fun u => if y i = D.project i u then 1 else 0) * D.step i

def slice (l : List I) (y : T.String) :=
  D.out * (l.map (D.factor y)).prod * D.input

def tensor (l : List I) (x : T.Entry) :=
  D.slice l (T.recorded x) (T.endpoint true x) (T.endpoint false x)

lemma layers (base l : List I) (x : T.Entry) (u : M) :
    (D.product base).layers D.assignment x (l.map D.gate) u =
    ((l.map (D.factor (T.recorded x))).prod * D.input) u (T.endpoint false x) := by
  induction l generalizing u with
  | nil =>
    rw [List.map_nil,Scheme.layers,List.map_nil,List.prod_nil,Matrix.one_mul]
    rfl
  | cons i l ih =>
    rw [List.map_cons,Scheme.layers,List.map_cons,List.prod_cons,Matrix.mul_assoc,Matrix.mul_apply]
    simp only [D.entry,ih,factor,assignment,Matrix.diagonal_mul]
    apply sum_congr rfl
    intro v _
    split <;> simp

lemma restored (l : List I) :
    (D.product l).output D.assignment = D.tensor l := by
  funext x
  rw [Scheme.output,tensor,slice,Matrix.mul_assoc,Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  exact congrArg (D.out (T.endpoint true x) i * ·) (D.layers l l x i)

variable [Fintype I]

structure Bounds (H : ℝ) : Prop where
  input : Bounded D.input H
  out : Bounded D.out H
  step : ∀ i, Bounded (D.step i) H

omit [DecidableEq M] in
lemma norm (h : D.Bounds H) : ∀ z, ‖D.assignment z‖ ≤ H := by
  rintro (⟨u,x⟩|⟨x,u⟩|⟨i,v,u⟩)
  · exact h.input.entry _ _
  · exact h.out.entry _ _
  exact (h.step i).entry _ _

end Plain
end AtgCheck.Route
