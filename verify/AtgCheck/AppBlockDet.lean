import AtgCheck.AppGrouped

/-! Direct sums of independent spaces. The selected minor is block
diagonal exactly when all blocks have the right sizes. If one size is
wrong, both the full determinant and the product vanish. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

def byBlock (e : J → R → I) : J ×ₗ R → J ×ₗ I :=
  fun p => toLex ((ofLex p).1,e (ofLex p).1 (ofLex p).2)

lemma picked_blocks {s : Row (J ×ₗ I)} {e : J → R → I}
    (p : ∀ j, Picks (e j) (group s j)) :
    Picks (byBlock e) s := by
  constructor
  · rintro ⟨j,r⟩ ⟨k,t⟩ h
    change toLex (j,e j r) = toLex (k,e k t) at h
    obtain ⟨rfl,u⟩ := Prod.mk.inj (toLex.injective h)
    obtain rfl := (p j).inj u
    rfl
  rintro ⟨j,i⟩
  change group s j i = 1 ↔ _
  rw [(p j).hit]
  constructor
  · rintro ⟨r,rfl⟩
    exact ⟨toLex (j,r),rfl⟩
  rintro ⟨⟨k,t⟩,h⟩
  change toLex (k,e k t) = toLex (j,i) at h
  obtain ⟨rfl,u⟩ := Prod.mk.inj (toLex.injective h)
  exact ⟨t,u⟩

variable [Fintype R] [Fintype J] [LinearOrder J] [LinearOrder R] [LinearOrder I]

lemma block_invs (e : J → R → I) :
    invs (byBlock e) = ∑ j, invs (e j) := by
  rw [invs,upper_lex]
  have zeq : upper (fun j k => ∑ i, ∑ l, revBit (byBlock e) (toLex (j,i)) (toLex (k,l))) = 0 := by
    apply Eq.trans (ExteriorCost.upper_congr (g := fun _ _ => 0) ?_)
    · simp [upper]
    intro j k h
    simp [revBit,byBlock,Prod.Lex.toLex_lt_toLex,h.not_gt,h.ne.symm]
  rw [zeq,add_zero]
  refine sum_congr rfl fun j _ => ExteriorCost.upper_congr (fun i l _ => ?_)
  simp [revBit,byBlock,Prod.Lex.toLex_lt_toLex]

variable (v : J → Columns K I R)

omit [LinearOrder I] in
lemma block_minor (e : J → R → I) :
    (minor (block v) (byBlock e)).det = ∏ j, (minor (v j) (e j)).det := by
  let f : R × J ≃ J ×ₗ R := (Equiv.prodComm ..).trans toLex
  have h : (minor (block v) (byBlock e)).submatrix f f =
      Matrix.blockDiagonal (fun j => minor (v j) (e j)) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases t : j = l
    · subst l
      simp [minor,block,byBlock,f]
    simp [minor,block,byBlock,f,t,Matrix.blockDiagonal_apply]
  rw [← Matrix.det_submatrix_equiv_self f,h,Matrix.det_blockDiagonal]

lemma determinant_block_good (s : Row (J ×ₗ I)) {e : J → R → I}
    (p : ∀ j, Picks (e j) (group s j)) :
    determinant (block v) s = ∏ j, determinant (v j) (group s j) := by
  rw [determinant_eq _ (picked_blocks p),block_invs,phase_sum,block_minor,← prod_mul_distrib]
  exact prod_congr rfl fun j _ => (determinant_eq (v j) (p j)).symm

lemma determinant_block [Fintype I] (s : Row (J ×ₗ I)) :
    determinant (block v) s = ∏ j, determinant (v j) (group s j) := by
  by_cases sizes : ∀ j, hammingWeight (group s j) = Fintype.card R
  · choose e he using fun j => picks_exists (sizes j)
    exact determinant_block_good v s he
  have z : determinant (block v) s = 0 := not_ne_iff.mp fun h =>
    sizes (block_size _ _ ((determinant_ne ..).mp h))
  obtain ⟨j,hj⟩ := not_forall.mp sizes
  rw [z,prod_eq_zero (mem_univ j) (not_ne_iff.mp fun h => hj (determinant_size _ h))]

end AtgCheck.Scored
