import AtgCheck.TagRouteSlots

/-! Concatenated uses uniquely split into child-width transports. Every trivalent flag is determined by the count before any call is invoked. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Packing
variable {w h b m u v : ℕ}

def padded (p : 0 < h) (x : Fin n → Bool) (i : Fin (slots n h)) (j : Fin h) :=
  Function.extend (split p n) x (fun _ => false) (i,j)

lemma bit (p : 0 < h) (x : Fin n → Bool) (i : Fin n) :
    padded p x (split p n i).1 (split p n i).2 = x i :=
  (split p n).injective.extend_apply _ _ _

lemma pad (p : 0 < h) (x : Fin n → Bool) (i : Fin (slots n h)) (j : Fin h)
    (e : n ≤ i.val*h+j.val) : padded p x i j = false := by
  apply Function.extend_apply'
  rintro ⟨k,z⟩
  have a : k.val / h = i.val := congrArg (fun x => x.1.val) z
  have b : k.val % h = j.val := congrArg (fun x => x.2.val) z
  rw [← a,← b,Nat.mul_comm,Nat.div_add_mod] at e
  exact k.isLt.not_ge e

lemma faithful (p : 0 < h) : Function.Injective (padded (n:=n) p) := by
  intro x y e
  funext i
  rw [← bit p x i,e,bit]

structure Group (n h : ℕ) where
  actual : ℕ
  src : Fin actual ↪ Fin n
  dst : Fin actual ↪ Fin n
  positive : 0 < h

namespace Group
variable (G : Group n h)

abbrev Child (n h : ℕ) := Fin (slots n h)
abbrev Job (t : Child n h) := {i : Fin G.actual // i.val / h = t.val}

def flag (t : Child n h) := decide (t.val < slots G.actual h)
def slot (t : Child n h) : G.Job t ↪ Fin h where
  toFun i := (split G.positive G.actual i.val).2
  inj' i j e := by
    apply Subtype.ext
    exact (split G.positive G.actual).injective (Prod.ext (Fin.ext (i.property.trans j.property.symm)) e)

lemma full (t : Child n h) : Fintype.card (G.Job t) ≤ h := by
  simpa using Fintype.card_le_of_injective _ (G.slot t).injective

lemma enabled (t : Child n h) : G.flag t = true ↔ Nonempty (G.Job t) := by
  rw [flag,decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨i,a⟩ := first G.positive ⟨t.val,h⟩
    exact ⟨i,congrArg Fin.val a⟩
  rintro ⟨i,eq⟩
  exact eq ▸ eligible G.positive i

end Group
end Packing

end AtgCheck.TagRoute
