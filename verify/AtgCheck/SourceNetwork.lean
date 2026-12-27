import AtgCheck.SourceChannels

/-! The original wire assignment and the expanded self-loop assignment
have the same signed value and support. Positions are split between
the principal tables and the equations connecting successive copies.
The open input is fixed throughout this correspondence. -/
noncomputable section
namespace AtgCheck.Source
open Tasks Tasks.Replicas Repack Finset
open scoped Classical
local instance : Zero Bool := ⟨false⟩

variable {V W X J : Type} {g l : ℕ}

namespace Block
variable (b : Block V W g l) [Fintype V]

def product (y : W → Pair g l → Bool) := ∏ v, ∏ h, b.score y v h

theorem contraction (x : W → Whole g l → Bool) :
    b.product (fieldMap g l W x) = full b.table b.wire b.shift x := by
  rw [←same_product]
  exact prod_congr rfl fun v _ => prod_congr rfl fun h _ => b.group _ v h

end Block

variable (b : Block V (X ⊕ W) g l)

structure Expansion (p : Pad W J) where
  relay : Relay p
  port : ∀ v, Fin (b.legs v) → (X ⊕ J)
  reads : ∀ v i, match port v i with
    | .inl u => b.wire v i = .inl u
    | .inr j => ∃ w, b.wire v i = .inr w ∧ p.origin j = some w

namespace Expansion
variable {b} {p : Pad W J} (d : Expansion b p)

def expanded : Block V (X ⊕ J) g l where
  legs := b.legs
  order := b.order
  shift := b.shift
  data := b.data
  uniform := b.uniform
  same := b.same
  wire := d.port

variable (x : X → Whole g l → Bool)

theorem source (a : W → Whole g l → Bool) (v : V) (i : Fin (b.legs v)) :
    Sum.elim x (p.push a) (d.port v i) = Sum.elim x a (b.wire v i) := by
  have h := d.reads v i
  cases eq : d.port v i with
  | inl u =>
    simp only [eq] at h
    rw [h]
    rfl
  | inr j =>
    simp only [eq] at h
    obtain ⟨w,e,f⟩ := h
    simp [e,f,Pad.push]

variable [Fintype V]

def assembled (y : J → Whole g l → Bool) :=
  d.expanded.product (fieldMap g l _ (Sum.elim x y))

theorem agrees (a : W → Whole g l → Bool) :
    d.assembled x (p.push a) = full b.table b.wire b.shift (Sum.elim x a) := by
  rw [assembled,Block.contraction]
  unfold full
  refine prod_congr rfl fun v _ => prod_congr rfl fun z _ => ?_
  apply congrArg (b.table v z)
  exact funext fun i => congrFun (d.source x a v i) _

def path (y : J → Whole g l → Bool) :=
  if d.relay.linked y then d.assembled x y else 0

variable [Fintype W] [Fintype J]

theorem total (q : ℤ → ℤ) (zero : q 0 = 0) :
    (∑ y, q (d.path x y)) =
      ∑ a, q (full b.table b.wire b.shift (Sum.elim x a)) := by
  refine Eq.trans ?_ (d.relay.contraction
    (fun a => q (full b.table b.wire b.shift (Sum.elim x a))))
  refine sum_congr rfl fun y _ => ?_
  by_cases h : d.relay.linked y
  · have e : p.push (p.pull y) = y := funext (d.relay.sound h)
    rw [path,if_pos h,if_pos h,← d.agrees, e]
  rw [path,if_neg h,if_neg h,zero]

theorem values :
    (∑ y, d.path x y) = (∑ a, full b.table b.wire b.shift (Sum.elim x a)) ∧
    (∑ y, |d.path x y|) = ∑ a, |full b.table b.wire b.shift (Sum.elim x a)| :=
  ⟨d.total x id rfl,d.total x abs (abs_zero)⟩

end Expansion
end AtgCheck.Source
