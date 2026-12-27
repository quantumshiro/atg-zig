import AtgCheck.ZigMatrixFinite

/-! The checked Matrix methods compute Mathlib addition, matrix
multiplication and the Kronecker product under canonical row-major
reindexing. The statements quantify over the loop programs' actual
heap, scalar dispatch and size checks. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e out : Mat} {g : Heap K} {allow : Stop → Prop} {P : Heap K → Mat → Prop}
variable {rep : K → R → Prop} {X Y : ℕ → ℕ → R}
variable {k l u t : ℕ} [Ring R]
variable {F G : Table m n R} {H : Table m k R} {J : Table k n R} {T : Table k l R}

theorem matrix_add (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (errors : CheckedErrors allow) (hd : Represents p rep h d F) (he : Represents p rep h e G)
    (owner : ℕ) :
    Computes p h owner allow rep (F+G) (add.run p fuel (links p fuel f) (d,owner,e,()) h) := by
  have q := add_correct p fuel f h d e owner allow rep (coeff F) (coeff G) law errors hd.model he.model
  dsimp only at q
  have valid : ¬ (d.rows ≠ e.rows ∨ d.cols ≠ e.cols) := by rw [hd.rows,he.rows,hd.cols,he.cols]; simp
  rw [if_neg valid,hd.rows,hd.cols] at q
  exact Computes.lift q (fun i j => by simp [added])

theorem matrix_mul (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (errors : CheckedErrors allow) (hd : Represents p rep h d H) (he : Represents p rep h e J)
    (owner : ℕ) :
    Computes p h owner allow rep (H*J) (mul.run p fuel (links p fuel f) (d,owner,e,()) h) := by
  have q := multiply fuel law errors hd.model he.model (hd.cols.trans he.rows.symm) owner
  rw [hd.rows,hd.cols,he.cols] at q
  exact Computes.lift q (dot_apply H J)

theorem matrix_kron (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (errors : CheckedErrors allow) (hd : Represents p rep h d F) (he : Represents p rep h e T)
    (hr : Fits p (m*k)) (hc : Fits p (n*l)) (owner : ℕ) :
    Computes p h owner allow rep (tensorProduct F T)
      (kronecker.run p fuel (links p fuel f) (d,owner,e,()) h) := by
  have q := kronecker_correct p fuel f h d e owner allow rep (coeff F) (coeff T)
    law errors hd.model he.model
  dsimp only at q
  unfold Fits at hr hc
  rw [hd.rows,hd.cols,he.rows,he.cols,if_pos ⟨hr,hc⟩] at q
  exact Computes.lift q (kron_apply F T)

/-- On matching shapes the comparison loop decides Mathlib equality. -/
theorem matrix_eql (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (hd : Represents p rep h d F) (he : Represents p rep h e G) :
    ∃ b : Bool, eql.run p fuel f (d,e,()) h = (h,.ok b) ∧ (b = true ↔ F = G) := by
  obtain ⟨b,hb,eq⟩ := eql_correct p fuel f h d e allow rep (coeff F) (coeff G) law hd.model he.model
  refine ⟨b,hb,eq.trans ⟨?_,?_⟩⟩
  · intro c
    apply Matrix.ext
    intro i j
    simpa only [coeff_fin] using c.2.2 _ _
      (i.isLt.trans_eq hd.rows.symm) (j.isLt.trans_eq hd.cols.symm)
  intro e
  subst G
  exact ⟨hd.rows.trans he.rows.symm,hd.cols.trans he.cols.symm,fun _ _ _ _ => rfl⟩

theorem matrix_identity (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (h : Heap K) (owner : ℕ) (hn : Fits p n) :
    Computes p h owner Family.Never rep (1 : Table n n R)
      (identity.run p fuel (links p fuel f) (owner,n,()) h) := by
  apply (identity_correct p fuel f h owner n hn).map
  intro g out ready entries i j hi hj
  have ri := hi.trans_eq ready.rows
  have cj := hj.trans_eq ready.cols
  have e := Mat.Entry.eq_iff.mp (entries i j hi hj)
  rw [coeff_eq _ ri cj,Matrix.one_apply]
  by_cases eq : i = j
  · subst j
    simp only [diagonal,if_true] at e ⊢
    exact ⟨_,e,law.one⟩
  have ne : (⟨i,ri⟩ : Fin n) ≠ ⟨j,cj⟩ := fun he => eq (congrArg Fin.val he)
  rw [if_neg ne]
  rw [diagonal,if_neg eq] at e
  exact ⟨_,e,law.zero⟩

end Mtx
end AtgCheck.Zig.Dense
