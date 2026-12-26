import AtgCheck.AppDeterminant
import Mathlib.Data.Prod.Lex

/-! Group slots in blocks, preserving the order within each block.
An independent set of selected columns in a block fits in its own
summand. Equality of all block sizes follows from the total size. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

def group (s : J ×ₗ I → X) (j : J) (i : I) := s (toLex (j,i))
def collect (s : J → I → X) (i : J ×ₗ I) := s (ofLex i).1 (ofLex i).2
@[simp] lemma group_collect (s : J → I → X) : group (collect s) = s := rfl
@[simp] lemma collect_group (s : J ×ₗ I → X) : collect (group s) = s := rfl

def groupEquiv (J I X : Type) : (J ×ₗ I → X) ≃ (J → I → X) :=
  ⟨group,collect,fun _ => rfl,fun _ => rfl⟩

lemma sum_lex [Fintype I] [Fintype J] {M : Type} [AddCommMonoid M] (f : J ×ₗ I → M) :
    ∑ p, f p = ∑ j, ∑ i, f (toLex (j,i)) := by
  rw [← Equiv.sum_comp (toLex : J × I ≃ J ×ₗ I) f]
  exact Fintype.sum_prod_type _

lemma upper_lex [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    (f : J ×ₗ I → J ×ₗ I → Bit) :
    upper f = (∑ j, upper (fun i k => f (toLex (j,i)) (toLex (j,k)))) +
      upper (fun j l => ∑ i, ∑ k, f (toLex (j,i)) (toLex (l,k))) := by
  have e (j l : J) (i k : I) (x : Bit) :
      (if toLex (j,i) < toLex (l,k) then x else 0) =
      (if j = l then if i < k then x else 0 else 0) + (if j < l then x else 0) := by
    by_cases h : j = l
    · subst l; simp [Prod.Lex.toLex_lt_toLex]
    simp [Prod.Lex.toLex_lt_toLex,h]
  simp only [upper,sum_filter,sum_lex,e,sum_add_distrib]
  simp_rw [← ite_sum_zero]
  simp
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  simp only [← ite_sum_zero]

lemma occupied [Fintype I] (s : Row I) :
    Fintype.card {i // s i = 1} = hammingWeight s := by
  rw [Fintype.card_subtype,card_filter,hammingWeight]
  refine sum_congr rfl fun i _ => ?_
  rcases ExteriorCost.cases_bit (s i) with h|h <;> simp [h]

lemma basisAt.subset {v : Columns K I R} {s : Row I} (h : basisAt v s)
    (f : J → I) (hf : Function.Injective f) (sel : ∀ j, s (f j) = 1) :
    LinearIndependent K (v ∘ f) := by
  obtain ⟨e,p,l⟩ := h
  choose a ha using (fun j => (p.hit _).mp (sel j))
  have inj : Function.Injective a := fun i j eq => hf ((ha i).symm.trans ((congrArg e eq).trans (ha j)))
  rw [show v ∘ f = (v ∘ e) ∘ a by funext j; simp [ha]]
  exact l.comp _ inj

lemma size_by_map {S : Type} [Fintype I] [Fintype R]
    {v : Columns K J S} {s : Row J} (h : basisAt v s) (f : I → J) (hf : Function.Injective f)
    (w : Columns K I R) (L : (R → K) →ₗ[K] (S → K)) (eq : ∀ i, L (w i) = v (f i)) :
    hammingWeight (s ∘ f) ≤ Fintype.card R := by
  let a : {i // (s ∘ f) i = 1} → I := Subtype.val
  have li := h.subset (f ∘ a) (hf.comp Subtype.val_injective) (fun i => i.prop)
  have lift : LinearIndependent K (w ∘ a) := by
    apply LinearIndependent.of_comp L
    rw [show L ∘ w ∘ a = v ∘ (f ∘ a) by funext j; simp [eq]]
    exact li
  rw [← occupied]
  simpa only [Module.finrank_pi] using lift.fintype_card_le_finrank

def block (v : J → Columns K I R) : Columns K (J ×ₗ I) (J ×ₗ R) :=
  fun i r => if (ofLex r).1 = (ofLex i).1 then v (ofLex i).1 (ofLex i).2 (ofLex r).2 else 0

def embed (j : J) : (R → K) →ₗ[K] (J ×ₗ R → K) where
  toFun v r := if (ofLex r).1 = j then v (ofLex r).2 else 0
  map_add' x y := by funext r; by_cases e : (ofLex r).1 = j <;> simp [e]
  map_smul' t x := by funext r; by_cases e : (ofLex r).1 = j <;> simp [e]

lemma block_size [Fintype I] [Fintype R] [Fintype J]
    (v : J → Columns K I R) (s : Row (J ×ₗ I)) (h : basisAt (block v) s) :
    ∀ j, hammingWeight (group s j) = Fintype.card R := by
  have le (j) : hammingWeight (group s j) ≤ Fintype.card R :=
    size_by_map h (fun i => toLex (j,i))
      (fun _ _ e => (Prod.mk.inj (toLex.injective e)).2) (v j) (embed j) (fun _ => rfl)
  obtain ⟨_,p,_⟩ := h
  have eq := p.card
  rw [hammingWeight,sum_lex,Fintype.card_congr (ofLex : J ×ₗ R ≃ J × R),Fintype.card_prod] at eq
  have same : (∑ j, hammingWeight (group s j)) = ∑ _ : J, Fintype.card R := by
    simpa [hammingWeight,group] using eq
  exact fun j => (sum_eq_sum_iff_of_le (fun i _ => le i)).mp same j (mem_univ _)

end AtgCheck.Scored
