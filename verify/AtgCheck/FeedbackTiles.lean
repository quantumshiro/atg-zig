import AtgCheck.FeedbackPorts

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

/-! The sorted memory log splits into exact power-of-two tiles.
A high comparator bit exchanges complete aligned vectors.
A low bit only permutes offsets inside the task. -/

namespace Tiles
open Batcher Memory
variable {a b : ℕ} {R : Type}

abbrev Cell (a b : ℕ) := Tick a × Tick b

def rank (a b : ℕ) : Cell a b ≃ Tick (a+b) :=
  finProdFinEquiv.trans (finCongr (pow_add 2 a b).symm)

lemma index (x : Cell a b) : (rank a b x).val = x.1.val * 2^b + x.2.val := by
  change x.2.val + 2^b * x.1.val = _
  ac_rfl

def peer (j : Fin (a+b)) (x : Cell a b) : Cell a b :=
  if e : j.val < b then (x.1,xorBit ⟨_,e⟩ x.2)
  else (xorBit ⟨j.val-b,by omega⟩ x.1,x.2)

lemma mate (j : Fin (a+b)) (x : Cell a b) :
    rank a b (peer j x) = xorBit j (rank a b x) := by
  apply Fin.ext
  change _ = partner j (rank a b x)
  rw [index,index,peer]
  split
  next h => exact (partner_local _ x.2.isLt h).symm
  next h => exact (partner_cross _ x.2.isLt (le_of_not_gt h)).symm

theorem involution (j : Fin (a+b)) (x : Cell a b) :
    peer j (peer j x) = x := by
  apply (rank a b).injective
  rw [mate,mate]
  exact Fin.ext (partner_partner ..)

variable [LinearOrder R]

def compare (l : Batcher.Layer (a+b)) (x : Cell a b) (own other : R) :=
  if l.minSel (rank a b x) then min own other else max own other

def transfer (l : Batcher.Layer (a+b)) (u v : Wires (a+b) R) (exchange : Cell a b → R) :=
  (∀ x, exchange x = u (rank a b x)) ∧ ∀ x, v (rank a b x) =
    compare l x (u (rank a b x)) (exchange (peer l.j x))

theorem one (l : Batcher.Layer (a+b)) (u v : Wires (a+b) R) (z : Cell a b → R) :
    transfer l u v z ↔ z = u ∘ rank a b ∧ v = advance u l := by
  constructor
  · rintro ⟨h,k⟩
    refine ⟨funext h,funext fun i => ?_⟩
    obtain ⟨x,rfl⟩ := (rank a b).surjective i
    rw [k,h,mate]
    rfl
  rintro ⟨rfl,rfl⟩
  refine ⟨fun _ => rfl,fun x => ?_⟩
  rw [Function.comp_apply,mate]
  rfl

abbrev Passes (n : ℕ) := Fin (layers n).length
abbrev States (n : ℕ) (R : Type) := Fin ((layers n).length+1) → Wires n R

def checked (u : Wires (a+b) R) (v : States (a+b) R)
    (z : Passes (a+b) → Cell a b → R) :=
  v 0 = u ∧ ∀ i, transfer ((layers (a+b)).get i) (v i.castSucc) (v i.succ) (z i)

theorem whole (u : Wires (a+b) R) (v : States (a+b) R)
    (z : Passes (a+b) → Cell a b → R) :
    checked u v z ↔ v = logbook u ∧ z = fun i => v i.castSucc ∘ rank a b := by
  rw [checked,eq_logbook_iff]
  simp only [one,forall_and]
  exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,funext h.2.1⟩,fun h => ⟨h.1.1,congrFun h.2,h.1.2⟩⟩

end Tiles
end AtgCheck.Feedback
