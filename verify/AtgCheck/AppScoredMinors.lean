import AtgCheck.AppScoredLaplaceSign

/-! Tensor-product columns of [I | A] and minors of A ⊗ I.
The row order differs by one sign independent of the selected sets. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

def turns (I J : Type) : I ×ₗ J ≃ J ×ₗ I := ⟨turn,turn,fun _ => rfl,fun _ => rfl⟩

def assoc (I J : Type) : Twice I ×ₗ J ≃ Twice (I ×ₗ J) where
  toFun p := toLex ((ofLex (ofLex p).1).1,toLex ((ofLex (ofLex p).1).2,(ofLex p).2))
  invFun p := toLex (toLex ((ofLex p).1,(ofLex (ofLex p).2).1),(ofLex (ofLex p).2).2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma assoc_mono [LinearOrder I] [LinearOrder J] : StrictMono (assoc I J) := by
  rintro ⟨⟨b,i⟩,j⟩ ⟨⟨d,k⟩,l⟩
  change toLex (toLex (b,i),j) < toLex (toLex (d,k),l) →
    toLex (b,toLex (i,j)) < toLex (d,toLex (k,l))
  simp [Prod.Lex.toLex_lt_toLex]
  tauto

def tensorA (A : Matrix I I K) (n : ℕ) : Matrix (I ×ₗ Fin n) (I ×ₗ Fin n) K :=
  Matrix.of fun i j => if (ofLex i).2 = (ofLex j).2 then A (ofLex i).1 (ofLex j).1 else 0

variable [LinearOrder I] (A : Matrix I I K)

lemma tensorA_eq :
    augment (tensorA A n) ∘ assoc I (Fin n) =
      fun i => tensorColumns (augment A) n i ∘ turns I (Fin n) := by
  funext ⟨⟨b,i⟩,a⟩ ⟨j,c⟩
  change ((augment _ ∘ assoc _ _) (toLex (toLex (b,i),a))) (toLex (j,c)) =
    (tensorColumns (augment A) n (toLex (toLex (b,i),a)) ∘ turns I (Fin n)) (toLex (j,c))
  rw [Function.comp_apply,Function.comp_apply,show assoc _ _ (toLex (toLex (b,i),a)) =
    toLex (b,toLex (i,a)) from rfl,show turns _ _ (toLex (j,c)) = toLex (c,j) from rfl]
  cases b <;> by_cases t : c = a <;>
    simp [t,augment,both,collect,tensorA,tensorColumns,turn,block]

def subsetBlock (s : Sheet (Twice I) n) (side : Bool) := collect (group s side)

variable [Fintype I]

lemma aug_rows (s : Sheet (Twice I) n) :
    determinant (augment (tensorA A n)) (both (subsetBlock s false) (subsetBlock s true)) =
      signed (determinant (augment A)) s * phase K (invs (turns I (Fin n))) := by
  have h : Relabel (assoc I (Fin n)) (collect s) (both (subsetBlock s false) (subsetBlock s true)) :=
    ⟨(assoc ..).injective,by rintro ⟨⟨b,i⟩,j⟩; cases b <;> rfl,
      fun j g => (g ((assoc ..).surjective j)).elim⟩
  have z : inversions (assoc I (Fin n)) (collect s) = 0 := by
    refine Eq.trans (ExteriorCost.upper_congr (g := fun _ _ => 0) ?_) (by simp [upper])
    intro i j l
    simp [revBit,(assoc_mono l).not_gt]
  have e := relabel_det (augment (tensorA A n)) h
  rw [z,phase_zero,one_mul,tensorA_eq,determinant_rows,coefficient] at e
  exact e.symm

def minorEntry (A : Matrix I I K) (s : Sheet (Twice I) n) :=
  determinant (remainders (tensorA A n) (1 - subsetBlock s false)) (subsetBlock s true)

def complement (s : Sheet (Twice I) n) : Sheet (Twice I) n :=
  both (fun i => 1 - group s false i) (group s true)

omit [LinearOrder I] [Fintype I] in
lemma complement_inv : Function.Involutive (complement (I := I) (n := n)) := by
  intro s
  funext ⟨b,i⟩
  cases b
  · exact sub_sub_cancel _ _
  rfl

lemma minor_laplace (s : Sheet (Twice I) n) :
    signed (determinant (augment A)) (complement s) =
      minorEntry A s * phase K (staircase (1 - subsetBlock s false) + invs (turns I (Fin n))) := by
  have h := aug_rows A (complement s)
  rw [laplace] at h
  have e : subsetBlock (complement s) false = 1 - subsetBlock s false := rfl
  rw [e,show subsetBlock (complement s) true = subsetBlock s true from rfl] at h
  rw [minorEntry,phase_add,← mul_assoc,mul_comm _ (phase K (staircase _)),h,mul_assoc,phase_sq,mul_one]

end AtgCheck.Scored
