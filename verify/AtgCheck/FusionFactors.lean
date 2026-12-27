import AtgCheck.FusionFixed

/-! Regroup old factors and the six occurrence maps by physical site.
The check is local to each child. The list at each site is the actual
list of table and slice pairs from the postfix interpreter. -/
noncomputable section
namespace AtgCheck.Fusion
open Motif Tasks Finset
open scoped Classical

variable {I O V X : Type} [Fintype I] [Fintype O] [Fintype V]
  (c : I → Cell) (old : O → End c → End c → ℤ) (h : Choice c)
  (p : V → Position X)

def product (x y : End c) := ∏ o, old o x y
abbrev Factor (O I : Type) := O ⊕ I × Site
abbrev Child := Σ v, Fin (p v).children.length

def original (y : Arguments c h) : Factor O I → ℤ
  | .inl o => old o y.1.1 y.1.2
  | .inr (i,s) => (c i).entry (y.1.1 i) (y.1.2 i) (h i) (y.2 i) s

lemma source (y : Arguments c h) :
    value c (product c old) h y = ∏ i, original c old h y i := by
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  rfl

def entry (q : X × Private p) (j : Child p) :=
  factor ((p j.1).args q.1) (q.2 j.1).val ((p j.1).children.get j.2)

lemma combine (q : X × Private p) :
    opened p q = ∏ j, entry p q j := by
  rw [Fintype.prod_sigma]
  refine prod_congr rfl fun v _ => ?_
  have e := congrArg (fun l : List (Table × List Slice) =>
    (l.map (factor ((p v).args q.1) (q.2 v).val)).prod) (List.ofFn_get (p v).children)
  rw [List.map_ofFn,List.prod_ofFn] at e
  exact e.symm

lemma regroup (e : Child p ≃ Factor O I) (q : X × Private p) (y : Arguments c h)
    (reads : ∀ j, entry p q j = original c old h y (e j)) :
    value c (product c old) h y = opened p q := by
  rw [source,combine]
  exact (Fintype.prod_equiv e _ _ reads).symm

end AtgCheck.Fusion
