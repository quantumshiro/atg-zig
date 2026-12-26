import AtgCheck.AppFrame

/-! Block triangular minors. Once the second summand is filled, the
lower left block is invisible to the determinant. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

abbrev Twice (I : Type) := Bool ×ₗ I

def two (u v : X) (b : Bool) := if b then v else u
@[simp] lemma two_left (u v : X) : two u v false = u := rfl
@[simp] lemma two_right (u v : X) : two u v true = v := rfl

def both (u v : I → X) : Twice I → X := collect (two u v)
@[simp] lemma both_left (u v : I → X) (i) : both u v (toLex (false,i)) = u i := rfl
@[simp] lemma both_right (u v : I → X) (i) : both u v (toLex (true,i)) = v i := rfl

def twiceEquiv (R : Type) : R ⊕ R ≃ Twice R where
  toFun := Sum.elim (fun i => toLex (false,i)) (fun i => toLex (true,i))
  invFun z := if (ofLex z).1 then Sum.inr (ofLex z).2 else Sum.inl (ofLex z).2
  left_inv z := by cases z <;> rfl
  right_inv z := by rcases z with ⟨b,r⟩; cases b <;> rfl

variable (v w d : Columns K I R)

def lower : Columns K (Twice I) (Twice R) :=
  both (fun i => both (v i) (d i)) (fun i => both 0 (w i))

lemma lower_zero : lower v w 0 = block (two v w) := by
  funext l r
  rcases l with ⟨a,i⟩
  rcases r with ⟨b,j⟩
  change lower v w 0 (toLex (a,i)) (toLex (b,j)) = block (two v w) (toLex (a,i)) (toLex (b,j))
  cases a <;> cases b <;> simp [block,lower]

variable [Fintype R] [LinearOrder R]

lemma lower_minor (e : Bool → R → I) :
    (minor (lower v w d) (byBlock e)).det =
      (minor v (e false)).det * (minor w (e true)).det := by
  let f := twiceEquiv R
  have eq : (minor (lower v w d) (byBlock e)).submatrix f f =
      Matrix.fromBlocks (minor v (e false)) 0 (minor d (e false)) (minor w (e true)) := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [← Matrix.det_submatrix_equiv_self f,eq,Matrix.det_fromBlocks_zero₁₂]

variable [Fintype I] [LinearOrder I]

lemma lower_det (s : Row (Twice I)) (h : ∀ j, hammingWeight (group s j) = Fintype.card R) :
    determinant (lower v w d) s = determinant (block (two v w)) s := by
  choose e he using fun j => picks_exists (h j)
  rw [← lower_zero,determinant_eq _ (picked_blocks he),
    determinant_eq _ (picked_blocks he),lower_minor,lower_minor]

lemma lower_count (s : Row (Twice I)) (h : determinant (lower v w d) s ≠ 0) :
    hammingWeight (group s true) ≤ Fintype.card R :=
  size_by_map ((determinant_ne ..).mp h) (fun i => toLex (true,i))
    (fun _ _ e => (Prod.mk.inj (toLex.injective e)).2) w (embed true) (by
      intro i
      funext l
      rcases l with ⟨a,r⟩
      change (embed true) (w i) (toLex (a,r)) = lower v w d (toLex (true,i)) (toLex (a,r))
      cases a <;> simp [embed,lower])

lemma lower_complete (s : Sheet (Twice I) n) (h : signed (determinant (lower v w d)) s ≠ 0)
    (t : (∑ i, degree (group s true) i) = n * Fintype.card R) :
    ∀ a j, hammingWeight (group (row s a) j) = Fintype.card R := by
  have g := (signed_ne ..).mp h
  have e : (∑ a, hammingWeight (group (row s a) true)) = ∑ _ : Fin n, Fintype.card R := by
    simp only [hammingWeight,group,row]
    rw [sum_comm]
    simpa [degree,hammingWeight,group] using t
  intro a j
  have eq := (sum_eq_sum_iff_of_le (fun l _ => lower_count v w d _ (g l))).mp e a (mem_univ _)
  cases j with
  | true => exact eq
  | false =>
    have r := determinant_size _ (g a)
    have total : hammingWeight (group (row s a) true) + hammingWeight (group (row s a) false)
        = Fintype.card R + Fintype.card R := by
      rw [hammingWeight,sum_lex,Fintype.sum_bool,Fintype.card_congr (twiceEquiv R).symm,
        Fintype.card_sum] at r
      exact r
    rw [eq] at total
    exact Nat.add_left_cancel total

end AtgCheck.Scored
