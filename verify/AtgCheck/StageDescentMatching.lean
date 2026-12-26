import Mathlib.Combinatorics.Hall.Finite
import AtgCheck.StageDescentChain

noncomputable section
namespace AtgCheck.StageDescent
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Finset Filter
open scoped Classical Topology

/-! Split the first and last switch layers in the binary Beneš network.
A transversal of the entering and exiting pairs consumes exactly one
edge at every endpoint. The remaining edges form a second transversal,
including in the case of parallel edges. -/

namespace Binary
open Equiv
variable {α : Type}

def stage (f : α → Bool) : Perm (Bool × α) where
  toFun x := (x.1 ^^ f x.2, x.2)
  invFun x := (x.1 ^^ f x.2, x.2)
  left_inv x := by simp
  right_inv x := by simp

theorem twice (f : α → Bool) (x : Bool × α) : stage f (stage f x) = x :=
  (stage f).left_inv x

def parallel (p : Bool → Perm α) : Perm (Bool × α) where
  toFun x := (x.1,p x.1 x.2)
  invFun x := (x.1,(p x.1).symm x.2)
  left_inv x := by simp
  right_inv x := by simp

lemma parallel_apply (p : Bool → Perm α) (x : Bool × α) :
    parallel p x = (x.1,p x.1 x.2) := rfl

variable [Finite α]

theorem transversal (p : Perm (Bool × α)) :
    ∃ (f : α → Bool) (t : Perm α), ∀ a, (p (f a,a)).2 = t a := by
  let r (a : α) := univ.image (fun b : Bool => (p (b,a)).2)
  have hall (s : Finset α) : s.card ≤ (s.biUnion r).card := by
    have k : ((univ : Finset Bool) ×ˢ s).card ≤
        ((univ : Finset Bool) ×ˢ s.biUnion r).card := by
      apply card_le_card_of_injOn p _ p.injective.injOn
      rintro ⟨b,a⟩ h
      have ha := (mem_product.mp h).2
      exact mem_product.mpr ⟨mem_univ _,mem_biUnion.mpr
        ⟨a,ha,mem_image.mpr ⟨b,mem_univ _,rfl⟩⟩⟩
    simp only [card_product, card_univ, Fintype.card_bool] at k
    omega
  obtain ⟨t,ht,h⟩ := (all_card_le_biUnion_card_iff_existsInjective' r).mp hall
  have hx (a : α) : ∃ b : Bool, (p (b,a)).2 = t a := by
    obtain ⟨b,_,hb⟩ := mem_image.mp (h a)
    exact ⟨b,hb⟩
  choose f hf using hx
  exact ⟨f,ofBijective t ⟨ht,Finite.surjective_of_injective ht⟩,hf⟩

omit [Finite α] in
lemma other (p : Perm (Bool × α)) (t : Perm α)
    (h : ∀ a, p (false,a) = (false,t a)) (b : Bool) (a : α) :
    (p (b,a)).1 = b := by
  cases b
  · rw [h]
  by_contra! e
  have eq : p (true,a) = p (false,t.symm (p (true,a)).2) := by
    rw [h,apply_symm_apply]
    exact Prod.ext (Bool.eq_false_iff.mpr e) rfl
  cases p.injective eq

/-- Each fixed setting is a permutation. The two middle permutations
on half the addresses can now be routed independently. -/
theorem factor (p : Perm (Bool × α)) :
    ∃ (f g : α → Bool) (q : Bool → Perm α),
      ∀ x, p x = stage g (parallel q (stage f x)) := by
  obtain ⟨f,t,ht⟩ := transversal p
  let g (a : α) := (p (f (t.symm a),t.symm a)).1
  let m := (stage f).trans (p.trans (stage g))
  have zero (a : α) : m (false,a) = (false,t a) := by
    change ((p (false ^^ f a,a)).1 ^^ g (p (false ^^ f a,a)).2,
      (p (false ^^ f a,a)).2) = _
    simp [g,ht]
  have keep := other m t zero
  let u (b : Bool) (a : α) := (m (b,a)).2
  have inj (b) : Function.Injective (u b) := by
    intro a c e
    have h := m.injective (show m (b,a) = m (b,c) from
      Prod.ext ((keep b a).trans (keep b c).symm) e)
    exact congrArg Prod.snd h
  let q b := ofBijective (u b) ⟨inj b,Finite.surjective_of_injective (inj b)⟩
  have eq (x : Bool × α) : m x = parallel q x := Prod.ext (keep x.1 x.2) rfl
  refine ⟨f,g,q,fun x => ?_⟩
  rw [← eq]
  change p x = stage g (stage g (p (stage f (stage f x))))
  rw [twice,twice]

end Binary
end AtgCheck.StageDescent
