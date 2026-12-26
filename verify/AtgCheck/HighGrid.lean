import AtgCheck.Exceptional

/-! The high lane is split into the unconsumed index and R residues.
The residue then splits into the new base suffix and a local index. -/
noncomputable section
namespace AtgCheck.Repack
open Finset Walsh
open scoped BigOperators Classical
variable {H V : Type}

structure Grid (H V : Type) where
  R : ℕ
  rpos : 0 < R
  Q : ℕ
  order : Fin Q × Fin R ≃ H
  t : V → ℕ
  tpos : ∀ v, 0 < t v
  divides : ∀ v, t v ∣ R

namespace Grid
variable (c : Grid H V)

def low (v : V) := c.R / c.t v
lemma factor (v : V) : c.low v * c.t v = c.R := Nat.div_mul_cancel (c.divides v)
lemma height [Fintype H] : c.Q*c.R = Fintype.card H := by
  simpa [Fintype.card_prod] using Fintype.card_congr c.order

def residue (v : V) : Fin (c.low v) × Fin (c.t v) ≃ Fin c.R :=
  finProdFinEquiv.trans (finCongr (c.factor v))

lemma residue_val (v : V) (k : Fin (c.low v)) (j : Fin (c.t v)) :
    (c.residue v (k,j)).val = k.val*c.t v+j.val := by
  change j.val + c.t v*k.val = _
  ring

def digits (v : V) (q : Fin c.Q × Fin (c.low v)) (j : Fin (c.t v)) :=
  c.order (q.1,c.residue v (q.2,j))

def region (v : V) (q : Fin c.Q × Fin (c.low v)) :=
  univ.image (c.digits v q)

def groups (v : V) := univ.image (c.region v)

def stripe (i : Fin c.R) := univ.image fun q => c.order (q,i)

lemma digits_inj (v : V) (q : Fin c.Q × Fin (c.low v)) :
    Function.Injective (c.digits v q) := by
  intro j j' e
  exact (Prod.mk.inj ((c.residue v).injective (Prod.mk.inj (c.order.injective e)).2)).2

lemma region_inj (v : V) : Function.Injective (c.region v) := by
  intro a b e
  let i : Fin (c.t v) := ⟨0,c.tpos v⟩
  have h : c.digits v a i ∈ c.region v b := e ▸ mem_image_of_mem _ (mem_univ _)
  obtain ⟨j,_,eq⟩ := mem_image.mp h
  obtain ⟨u,w⟩ := Prod.mk.inj (c.order.injective eq)
  exact Prod.ext u.symm (Prod.mk.inj ((c.residue v).injective w)).1.symm

lemma group_size (v : V) (q) : (c.region v q).card = c.t v := by
  simp only [region,card_image_of_injective _ (c.digits_inj v q),card_univ,Fintype.card_fin]

lemma stripe_inj (i : Fin c.R) : Function.Injective (fun q => c.order (q,i)) :=
  fun _ _ eq => (Prod.mk.inj (c.order.injective eq)).1

lemma stripe_size (i : Fin c.R) : (c.stripe i).card = c.Q := by
  simp only [stripe,card_image_of_injective _ (c.stripe_inj i),card_univ,Fintype.card_fin]

lemma group_count (v : V) : (c.groups v).card = c.Q*c.low v := by
  simp only [groups,card_image_of_injective _ (c.region_inj v),card_univ,
    Fintype.card_prod,Fintype.card_fin]

theorem shape [Fintype H] : Shape c.R c.groups c.stripe where
  positive := c.rpos
  small := by
    intro v g hg
    obtain ⟨i,_,rfl⟩ := mem_image.mp hg
    rw [group_size]
    exact Nat.le_of_dvd c.rpos (c.divides v)
  total := by
    intro v
    rw [groups,sum_image (c.region_inj v).injOn]
    simp only [group_size,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
      smul_eq_mul,mul_assoc,c.factor,c.height]
  equal i := by rw [stripe_size,height]

end Grid
end AtgCheck.Repack
