import AtgCheck.AppKets

/-! Copy finitely many locally readable digits and then discard the
intermediate registers. The price uses OpenAI's exact copy bound on
each message with its own set of sources and destinations. -/
noncomputable section
namespace AtgCheck.Abelian
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical
open Finset
variable {K E C D J X Y : Type} [Field K]

namespace Ket

variable (P : Ket E C)

def append [Finite X] [Finite J] (b : X → E) (j : C → J) : Ket E C where
  X := P.X × (X → J)
  lay := P.lay.prod (Layout.shared b J)
  word c := (P.word c,fun _ => j c)
  inj := fun _ _ e => P.inj (congrArg Prod.fst e)

lemma sees_append [Finite X] [Finite J] (b : X → E) (j : C → J) (s : E) (c d : C) :
    (P.append b j).sees s c d ↔ P.sees s c d ∧ (∀ i, s = b i → j c = j d) :=
  Iff.rfl

lemma append_price [Infinite K] [Fintype J] [Nonempty J] [Fintype X] [Nonempty X]
    [Fintype Y] (p : Price K E) (a : X → E) (b : Y → E) (j : C → J)
    (read : ∀ u x y, P.sees (a u) x y → j x = j y) :
    p ((P.append b j).obj K) ≤ p (P.obj K) + (p.width (Sum.elim a b) - p.width a) * bits J := by
  let g := Function.extend P.word j (fun _ => Classical.ofNonempty)
  have ok (c) : g (P.word c) = j c := P.inj.extend_apply _ _ _
  have r (i x y) (hx : P.indicator K x ≠ 0) (hy : P.indicator K y ≠ 0)
      (h : P.lay.rel (a i) x y) : g x = g y := by
    have pick (z) (e : P.indicator K z ≠ 0) : ∃ c, P.word c = z := by
      by_contra no
      exact e (if_neg no)
    obtain ⟨c,rfl⟩ := pick x hx
    obtain ⟨d,rfl⟩ := pick y hy
    rw [ok,ok]
    exact read _ _ _ h
  have e : (P.append b j).indicator K = fun z : P.X × (Y → J) =>
      if ∀ k, z.2 k = g z.1 then P.indicator K z.1 else 0 := by
    funext z
    rcases z with ⟨x,y⟩
    by_cases h : x ∈ Set.range P.word
    · obtain ⟨c,rfl⟩ := h
      have test : (P.word c,y) ∈ Set.range (P.append b j).word ↔ ∀ k, y k = j c := by
        constructor
        · rintro ⟨d,v⟩
          have eq := P.inj (show P.word d = P.word c from congrArg Prod.fst v)
          subst d
          exact fun i => congrFun (congrArg Prod.snd v.symm) i
        exact fun w => ⟨c,Prod.ext rfl (funext w).symm⟩
      change (if (P.word c,y) ∈ Set.range (P.append b j).word then (1:K) else 0) = _
      simp [test,ok,indicator]
    have no : (x,y) ∉ Set.range (P.append b j).word := by
      rintro ⟨c,v⟩
      exact h ⟨c,congrArg Prod.fst v⟩
    change (if (x,y) ∈ Set.range (P.append b j).word then (1:K) else 0) = _
    simp [no,h,indicator]
  unfold obj
  rw [e]
  exact Copy.LabelMask.many p a b P.lay (P.indicator K) g r

variable [Finite C] [Nonempty C] [Infinite K]

theorem batch {I : Type} {A B D : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (D i)]
    [∀ i, Nonempty (A i)] [∀ i, Nonempty (D i)]
    (Q : Ket E C) (p : Price K E)
    (a : ∀ i, A i → E) (b : ∀ i, B i → E) (j : ∀ i, C → D i) (s : Finset I)
    (read : ∀ i ∈ s, ∀ u x y, P.sees (a i u) x y → j i x = j i y)
    (finish : ∀ t x y, P.sees t x y →
      (∀ i ∈ s, ∀ k, t = b i k → j i x = j i y) → Q.sees t x y) :
    p (Q.obj K) ≤ p (P.obj K) + ∑ i ∈ s,
      (p.width (Sum.elim (a i) (b i)) - p.width (a i)) * bits (D i) := by
  induction s using Finset.induction_on generalizing P with
  | empty =>
    rw [sum_empty,add_zero]
    exact P.le p Q (fun t x y h => finish _ _ _ h (by simp))
  | @insert i s hi ih =>
    have step := P.append_price p (a i) (b i) (j i) (read i (mem_insert_self ..))
    rw [sum_insert hi, ← add_assoc]
    refine le_trans (ih (P.append (b i) (j i)) ?_ ?_) (add_le_add_left step _)
    · intro k hk u x y e
      exact read k (mem_insert_of_mem hk) u x y e.1
    intro t x y h after
    refine finish _ _ _ h.1 ?_
    intro k hk
    rcases mem_insert.mp hk with rfl|old
    · exact h.2
    exact after _ old

end Ket
end AtgCheck.Abelian
