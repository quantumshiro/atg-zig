import AtgCheck.AppProjection

/-! The two symbols at a cut can come from different codewords if
and only if those codewords have the same state. Counting the states
uses only the joint injectivity of the two projections. -/
noncomputable section
namespace AtgCheck.Abelian
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Finset
variable {C L R : Type} [AddCommGroup C] [AddCommGroup L] [AddCommGroup R]
variable (l : C →+ L) (r : C →+ R)


abbrev States := C ⧸ (l.ker ⊔ r.ker)
abbrev state : C →+ States l r := QuotientAddGroup.mk' _

lemma join_iff (x y : C) :
    state l r x = state l r y ↔ ∃ z, l z = l x ∧ r z = r y := by
  simp only [state,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq,AddSubgroup.mem_sup,
    AddMonoidHom.mem_ker]
  constructor
  · rintro ⟨u,hu,v,hv,e⟩
    have s : x+u+v = y := by rw [add_assoc,e,add_neg_cancel_left]
    refine ⟨x+u, by rw [map_add,hu,add_zero],?_⟩
    rw [← s,map_add r (x+u),hv,add_zero]
  rintro ⟨z,u,v⟩
  exact ⟨-x+z,by rw [map_add,map_neg,u,neg_add_cancel],-z+y,
    by rw [map_add,map_neg,v,neg_add_cancel],by rw [add_assoc,add_neg_cancel_left]⟩

lemma left_state {x y : C} (h : l x = l y) : state l r x = state l r y :=
  (join_iff l r x y).mpr ⟨y,h.symm,rfl⟩

lemma right_state {x y : C} (h : r x = r y) : state l r x = state l r y :=
  (join_iff l r x y).mpr ⟨x,rfl,h⟩

lemma state_size [Finite C] (sep : Function.Injective fun x => (l x,r x)) :
    Nat.card (States l r) * Nat.card C = Nat.card l.range * Nat.card r.range := by
  let addPair (p : l.ker × r.ker) : ↥(l.ker ⊔ r.ker : AddSubgroup C) :=
    ⟨p.1.val + p.2.val, AddSubgroup.mem_sup.mpr ⟨_,p.1.prop,_,p.2.prop,rfl⟩⟩
  have both : Function.Bijective addPair := by
    constructor
    · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩ ⟨⟨u,hu⟩,⟨v,hv⟩⟩ e
      have q : x+y = u+v := congrArg Subtype.val e
      have ey : l y = l v := by
        simpa only [map_add,show l x = 0 from hx,show l u = 0 from hu,zero_add] using congrArg l q
      have ty : y = v := sep (Prod.ext ey (Eq.trans (show r y = 0 from hy) (Eq.symm hv)))
      subst v
      have tx := add_right_cancel q
      subst u; rfl
    rintro ⟨z,hz⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp hz
    exact ⟨(⟨_,hx⟩,⟨_,hy⟩),rfl⟩
  have q : Nat.card (States l r) * (Nat.card l.ker * Nat.card r.ker) = Nat.card C := by
    rw [← Nat.card_prod, Nat.card_congr (Equiv.ofBijective _ both)]
    exact AddSubgroup.index_mul_card _
  apply Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (Nat.card_pos (α := l.ker)) (Nat.card_pos (α := r.ker)))
  rw [mul_right_comm]
  calc
    _ = Nat.card C * Nat.card C := by rw [q]
    _ = _ := by rw [mul_mul_mul_comm (Nat.card l.range),card_map,card_map]

end AtgCheck.Abelian
