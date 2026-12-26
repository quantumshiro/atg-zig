import AtgCheck.S16Interpolation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Vanishing of all minors on a finite grid certifies the rank
of every specialization in the cut version of Definition 16.1. -/
noncomputable section
namespace AtgCheck.Transfer.Cut
open Module Matrix MvPolynomial Finset Interpolation
open scoped Classical
variable {ι κ : Type} [Fintype ι] [Fintype κ] {r n d : ℕ}

theorem pick {K : Type} [Field K] {A : Matrix ι κ K} (h : r ≤ A.rank) :
    ∃ a : Fin r → ι, LinearIndependent K (A.row ∘ a) := by
  obtain ⟨I,v,inj,span,li⟩ := exists_linearIndependent' K A.row
  let _ : Fintype I := Fintype.ofInjective v inj
  have card : Fintype.card I = A.rank := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp li, Set.finrank, span, A.rank_eq_finrank_span_row]
  let f := (Fin.castLEEmb (h.trans_eq card.symm)).trans (Fintype.equivFin I).symm.toEmbedding
  exact ⟨v ∘ f,li.comp f f.injective⟩

theorem rank_iff {K : Type} [Field K] (A : Matrix ι κ K) :
    A.rank ≤ r ↔ ∀ (a : Fin (r+1) → ι) (b : Fin (r+1) → κ), (A.submatrix a b).det = 0 := by
  constructor
  · intro h a b
    by_contra nz
    have h' := (A.rank_submatrix_le a b).trans h
    rw [rank_of_det_ne_zero nz,Fintype.card_fin] at h'
    omega
  intro h
  by_contra! gt
  obtain ⟨a,li⟩ := pick (Nat.succ_le_of_lt gt)
  let B := A.submatrix a id
  have e : Bᵀ.rank = r+1 := by
    rw [rank_transpose, LinearIndependent.rank_matrix (show LinearIndependent K B.row from li),
      Fintype.card_fin]
  obtain ⟨b,lb⟩ := pick e.ge
  have u : IsUnit (A.submatrix a b) :=
    linearIndependent_cols_iff_isUnit.mp lb
  exact ((isUnit_iff_isUnit_det _).mp u).ne_zero (h a b)

omit [Fintype ι] [Fintype κ] in
theorem determinant_degree {A : Matrix ι κ (MvPolynomial (Fin n) ℤ)}
    (h : ∀ i j, (A i j).totalDegree ≤ d) (a : Fin r → ι) (b : Fin r → κ) :
    (A.submatrix a b).det.totalDegree ≤ r*d := by
  rw [Matrix.det_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro σ _
  have e : (∏ i, A (a (σ i)) (b i)).totalDegree ≤ r*d := by
    apply (MvPolynomial.totalDegree_finsetProd _ _).trans
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin r) _ => h (a (σ i)) (b i))
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with s | s <;> simpa [s] using e

def nodes (d : ℕ) (i : Nodes d) : ℂ := i.val

def box (d : ℕ) : (n : ℕ) → Scheme n d
  | 0 => single d
  | n+1 => combine (box d n) (fun _ => nodes d) (fun _ i j h => by
      exact Fin.ext (Nat.cast_injective h))

theorem point (i : Grid n d) : (box d n).point i = fun j => nodes d (i j) := by
  induction n with
  | zero => exact funext fun k => Fin.elim0 k
  | succ n ih =>
    ext j
    cases j using Fin.cases with
    | zero => simp [box,combine,nextGrid]
    | succ j => simp [box,combine,nextGrid,ih,Fin.tail]

theorem unisolvent {p : MvPolynomial (Fin n) ℤ} (h : p.totalDegree ≤ d)
    (test : ∀ i : Grid n d, eval₂ (Int.castRingHom ℚ) (fun j => ((i j).val : ℚ)) p = 0)
    (z : Fin n → ℂ) : eval₂ (Int.castRingHom ℂ) z p = 0 := by
  let q := MvPolynomial.map (Int.castRingHom ℂ) p
  have hd : q.totalDegree ≤ d :=
    (Finset.sup_mono (MvPolynomial.support_map_subset (Int.castRingHom ℂ) p)).trans h
  have ez (i : Grid n d) : eval ((box d n).point i) q = 0 := by
    have hz := congrArg (Rat.castHom ℂ) (test i)
    unfold q
    rw [point,MvPolynomial.eval_map]
    change (Rat.castHom ℂ) (eval₂Hom _ _ _) = _ at hz
    have c : (Rat.castHom ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by ext; simp
    rw [MvPolynomial.map_eval₂Hom,c] at hz
    simpa [nodes,Function.comp_def] using hz
  have zero : q = 0 := by
    ext m
    rw [(box d n).coefficients _ hd m]
    simp [ez]
  unfold q at zero
  rw [←MvPolynomial.eval_map,zero,map_zero]


/-- The bound holds over all complex assignments as soon as it holds
on the small nonnegative integer box evaluated over the rationals. -/
theorem universal {A : Matrix ι κ (MvPolynomial (Fin n) ℤ)}
    (h : ∀ i j, (A i j).totalDegree ≤ d)
    (test : ∀ u : Grid n ((r+1)*d),
      (A.map (eval₂Hom (Int.castRingHom ℚ) (fun i => ((u i).val : ℚ)))).rank ≤ r)
    (z : Fin n → ℂ) : (A.map (eval₂Hom (Int.castRingHom ℂ) z)).rank ≤ r := by
  apply (rank_iff _).mpr
  intro a b
  let p := (A.submatrix a b).det
  have hz (u : Grid n ((r+1)*d)) :
      eval₂ (Int.castRingHom ℚ) (fun j => ((u j).val : ℚ)) p = 0 := by
    change eval₂Hom (Int.castRingHom ℚ) (fun j => ((u j).val : ℚ)) (A.submatrix a b).det = 0
    rw [RingHom.map_det]
    exact (rank_iff _).mp (test u) a b
  change ((eval₂Hom (Int.castRingHom ℂ) z).mapMatrix (A.submatrix a b)).det = 0
  rw [← RingHom.map_det]
  exact unisolvent (determinant_degree h a b) hz z

def bound (V : ι × κ → ℂ) (u : ℝ) :=
  ((Matrix.of fun i j => V (i,j)).rank : ℝ) ≤ 2 ^ u

def certificate (A : Matrix ι κ (MvPolynomial (Fin n) ℤ))
    (h : ∀ i j, (A i j).totalDegree ≤ d)
    (test : ∀ u : Grid n ((r+1)*d),
      (A.map (eval₂Hom (Int.castRingHom ℚ) (fun i => ((u i).val : ℚ)))).rank ≤ r)
    (V : ι × κ → ℂ) (z : Fin n → ℂ)
    (eq : ∀ i, V i = eval₂ (Int.castRingHom ℂ) z (A i.1 i.2)) :
    Certificate bound V (Real.logb 2 r) (Fin n) where
  φ i := A i.1 i.2
  z := z
  represents := eq
  valid x := by
    apply (Nat.cast_le.mpr (universal h test x)).trans
    by_cases hr : r = 0
    · simp [hr]
    exact (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm.le

end AtgCheck.Transfer.Cut
