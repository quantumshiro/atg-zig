import AtgCheck.FeedbackHalving

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

namespace Router
open Equiv

/-! Recursive destination-bit routing. Payloads of any type, including
a pair of rail ends, use the same map. Inverting it gives the order
used to write the instructions at the destination factor. -/

open Binary
variable {X Y Z : Type} {n r U : ℕ}

def combine (f : X → Address (n+1)) (e : ∀ b, {x // head f x = b} ≃ Y)
    (q : Bool → Y ≃ Address n × Z) : X ≃ Address (n+1) × Z :=
  (sigmaFiberEquiv (head f)).symm.trans
    ((sigmaCongrRight (fun b => (e b).trans (q b))).trans
    ((sigmaEquivProd _ _).trans ((prodAssoc ..).symm.trans (prodCongr (pack n) (Equiv.refl _)))))

lemma correct (f : X → Address (n+1)) (e : ∀ b, {x // head f x = b} ≃ Y)
    (q : Bool → Y ≃ Address n × Z)
    (h : ∀ b i, (q b i).1 = tail f ((e b).symm i).1) (x : X) :
    (combine f e q x).1 = f x := by
  change pack n (head f x, (q (head f x) (e _ ⟨x,rfl⟩)).1) = _
  rw [h, symm_apply_apply]
  exact whole ..

def initial (X : Type) : X ≃ Address 0 × X where
  toFun x := (Fin.elim0,x)
  invFun x := x.2
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim ..) rfl

def arrange (r U : ℕ) : ∀ (n : ℕ) (f : Slots (r+n) U → Address n), Balanced r U f →
    {e : Slots (r+n) U ≃ Address n × Slots r U // ∀ i, (e i).1 = f i}
  | 0,_,_ => ⟨initial _,fun _ => Subsingleton.elim ..⟩
  | n+1,f,h => by
    let sub (b : Bool) := arrange r U n _ (h.sub b)
    exact ⟨combine f h.split (fun b => (sub b).1),
      correct f h.split (fun b => (sub b).1) (fun b => (sub b).2)⟩

namespace Balanced
variable {f : Slots (r+n) U → Address n} (h : Balanced r U f)

def dispatch : Slots (r+n) U ≃ Address n × Slots r U := (arrange r U n f h).1

theorem destination (x : Slots (r+n) U) : (h.dispatch x).1 = f x :=
  (arrange r U n f h).2 x

def instruction (d : Address n) (port : Slots r U) := h.dispatch.symm (d,port)

theorem order (d : Address n) (port : Slots r U) : f (h.instruction d port) = d :=
  (h.destination _).symm.trans (congrArg Prod.fst (h.dispatch.apply_symm_apply (d,port)))

theorem copies {D : Type} (v : Slots (r+n) U → D) (x : Slots (r+n) U) :
    v (h.instruction (f x) (h.dispatch x).2) = v x := by
  rw [←h.destination x,instruction,Prod.mk.eta,symm_apply_apply]

end Balanced
end Router
end AtgCheck.Feedback
