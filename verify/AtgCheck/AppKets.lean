import OAI.NumberTheory.Transcendence.TensorRate.Copy.Cost

/-! Local transformations of finite indicator tensors. A ket is an
injective family of configurations. To project one such tensor to
another, it is enough to give a relabeling of the nonzero entries which
respects the information available at every location. -/
noncomputable section
namespace AtgCheck.Abelian
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical
open Finset
variable {K E C D J X Y : Type} [Field K]

structure Ket (E C : Type) where
  X : Type
  [fin : Finite X]
  lay : Layout E X
  word : C → X
  inj : Function.Injective word

attribute [instance] Ket.fin

namespace Ket

variable (P : Ket E C)

def sees (s : E) (x y : C) : Prop := P.lay.rel s (P.word x) (P.word y)

lemma lift [Nonempty C] (L : Layout E Y) (v : C → Y)
    (h : ∀ s x y, P.sees s x y → L.rel s (v x) (v y)) :
    ∃ g, P.lay.Local L g ∧ ∀ x, g (P.word x) = v x := by
  let o : C := Classical.ofNonempty
  let r (s : E) (x : P.X) :=
    if e : ∃ c, P.lay.rel s x (P.word c) then e.choose else o
  have read (s x c) (hx : P.lay.rel s x (P.word c)) : P.lay.rel s x (P.word (r s x)) := by
    let e : ∃ c, P.lay.rel s x (P.word c) := ⟨c,hx⟩
    simp only [r,dif_pos e]
    exact e.choose_spec
  choose g hg using fun x => L.glue (v o) (fun s => v (r s x))
  refine ⟨g,?_,?_⟩
  · intro s x y e
    apply L.trans (hg x s)
    refine L.trans ?_ (L.symm (hg y s))
    by_cases w : ∃ c, P.lay.rel s x (P.word c)
    · obtain ⟨c,t⟩ := w
      exact h s _ _ (P.lay.trans (P.lay.symm (read _ _ _ t))
        (P.lay.trans e (read _ _ _ (P.lay.trans (P.lay.symm e) t))))
    have z : ¬ ∃ c, P.lay.rel s y (P.word c) := by
      rintro ⟨c,t⟩
      exact w ⟨_,P.lay.trans e t⟩
    simp only [r,dif_neg w,dif_neg z]
    exact L.refl ..
  intro c
  apply L.separate
  intro s
  exact L.trans (hg _ s) (h _ _ _ (P.lay.symm (read _ _ _ (P.lay.refl _ _))))

variable (K) in
def indicator (x : P.X) : K := if x ∈ Set.range P.word then 1 else 0

variable (K) in
def obj := (Raw.of P.lay (P.indicator K)).obj

lemma nonzero [Nonempty C] : P.obj K ≠ 0 := by
  intro h
  have e : P.indicator K = 0 := Raw.obj_zero.mp h
  have w := congrFun e (P.word Classical.ofNonempty)
  simp [indicator] at w

lemma sum [Fintype P.X] [Fintype C] (v : P.X → K) :
    ∑ y, P.indicator K y * v y = ∑ x, v (P.word x) := by
  have h : ∀ y, P.indicator K y = ∑ x, if P.word x = y then 1 else 0 := by
    intro y
    by_cases e : y ∈ Set.range P.word
    · obtain ⟨x,rfl⟩ := e
      simp [indicator,P.inj.eq_iff]
    have no (x) : P.word x ≠ y := fun a => e ⟨_,a⟩
    simp [indicator,e,no]
  simp_rw [h,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

lemma res [Finite C] [Nonempty C] (Q : Ket E D) (e : C ≃ D)
    (h : ∀ s x y, P.sees s x y → Q.sees s (e x) (e y)) :
    (P.obj K).Res (Q.obj K) := by
  let := Fintype.ofFinite P.X
  let := Fintype.ofFinite C
  obtain ⟨g,hg,w⟩ := P.lift Q.lay (Q.word ∘ e) h
  apply Obj.res_obj.mpr
  change P.lay.Res (P.indicator K) Q.lay (Q.indicator K)
  rw [Layout.res_iff]
  refine ⟨_,Layout.pure_eq (hg.comp (Layout.local_fst _ _)) (Layout.local_snd _ _),?_⟩
  intro y
  rw [P.sum]
  simp only [w,Function.comp_apply]
  by_cases z : y ∈ Set.range Q.word
  · obtain ⟨t,rfl⟩ := z
    obtain ⟨x,rfl⟩ := e.surjective t
    simp [indicator,Q.inj.eq_iff]
  have no (x) : Q.word (e x) ≠ y := fun a => z ⟨_,a⟩
  simp [indicator,z,no]

lemma le [Finite C] [Nonempty C] (p : Price K E) (Q : Ket E C)
    (h : ∀ s x y, P.sees s x y → Q.sees s x y) :
    p (Q.obj K) ≤ p (P.obj K) :=
  p.res (P.res Q (Equiv.refl _) h)

lemma price_eq [Finite C] [Nonempty C] (p : Price K E) (Q : Ket E C)
    (h : ∀ s x y, P.sees s x y ↔ Q.sees s x y) :
    p (P.obj K) = p (Q.obj K) :=
  le_antisymm (Q.le p P fun s x y => (h s x y).mpr) (P.le p Q fun s x y => (h s x y).mp)

end Ket
end AtgCheck.Abelian
