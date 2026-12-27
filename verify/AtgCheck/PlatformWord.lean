import AtgCheck.PlatformRecipe
import AtgCheck.PlatformCover

/-! Decompose a Boolean function of the entire source word into its
accepting words. Only an exact match contributes, for every exterior
and every old exponent. The number of public labels can be exponential. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Dispatch.Source
open OAI.NumberTheory.Transcendence Tensor TensorRate TensorRate.Copy
open StageDescent StageDescent.Series Budget Finset
open scoped Classical

variable {F : Type} {frame : Bundle F} {s : Size} {d t v D : ℕ}
  (u : Board frame s d t) (f : Word d → Bool)

abbrev Row := {q // f q = true}

theorem card : Fintype.card (Row f) ≤ 2^d := (Fintype.card_subtype_le _).trans_eq (words d)

def accept (r : Row f) (q : Word d) : Bool := decide (q = r.val)

theorem exact (q : Word d) :
    ((f q).toNat:ℚ) = ∑ r : Row f, ((accept f r q).toNat:ℚ) := by
  by_cases h : f q = true
  · rw [sum_eq_single_of_mem (⟨q,h⟩ : Row f) (mem_univ _)]
    · simp [accept,h]
    · intro r _ ne
      have diff : q ≠ r.val := fun e => ne (Subtype.ext e.symm)
      simp [accept,diff]
  · have off (r : Row f) : q ≠ r.val := fun e => h (e.symm ▸ r.property)
    simp [accept,off,Bool.eq_false_iff.mpr h]

def pins (i : Fin d) : Fin u.pins := Fin.natAdd u.rails (Fin.castAdd u.bucket i)

def gates (r : Row f) : Option Unit → List (Link.Op u.pins)
  | none => []
  | some _ => BitTask.Cover.heads (pins u) r.val

theorem count (r : Row f) : ∑ i, (gates u f r i).length = d := by
  simp [gates,Fintype.sum_option,BitTask.Cover.heads]

variable {u} (y : Display u.Input frame.Index v D)
def task (r : Row f) : Task y.Port frame.Index :=
  BitTask.read (fun p _ => accept f r p.2.1)

theorem expand (agree : ∀ p x, y.graph p x = (f p.2.1).toNat) (p x) :
    (y.graph p x:ℚ) = ∑ r : Row f, (2:ℚ)^(0:ℤ) * ((task f y r).integer p x:ℚ) := by
  simp only [agree,task,BitTask.value,Int.cast_natCast,zpow_zero,one_mul]
  exact exact f p.2.1

theorem score (hd : 0 < d) (r : Row f) (p : y.Port) (x : frame.Index) (o : Output u) (w : Word o.length)
    (owner : Option Unit → Fin t) (a : (task f y r).graph.Wire) (j : Option Unit) :
    Product.scores (o.visible p.2.1 (owner j) x w) (gates u f r j) =
      (task f y r).eval j p x a := by
  let op : Link.Op u.pins := {
    pins := fun _ => pins u ⟨0,hd⟩
    rule := fun _ => if accept f r p.2.1 then 1 else 0
    bounded := fun _ => by split <;> norm_num }
  have eval := BitTask.score (fun (p : y.Port) (_ : frame.Index) => accept f r p.2.1)
    p x a op (fun i => o.visible p.2.1 (owner i) x w) rfl j
  refine Eq.trans ?_ eval
  cases j with
  | none => rfl
  | some j =>
    change Product.scores _ (BitTask.Cover.heads (pins u) r.val) = Product.scores _ [op]
    rw [BitTask.Cover.first]
    have same : o.visible p.2.1 (owner (some j)) x w ∘ pins u = p.2.1 := o.source ..
    simp [same,Product.scores,op,accept]

end AtgCheck.Feedback.Bridge.Dispatch.Source
