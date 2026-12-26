import AtgCheck.AppSigns
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The one-color entry is the determinant of the selected columns,
in increasing order. A signed determinant in any enumeration has the
same value. Nonzero entries are exactly the indexed bases. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

abbrev Columns (K I R : Type) := I → R → K

variable (v : Columns K I R)

def spans := Submodule.span K (Set.range v) = ⊤
def minor (e : R → I) : Matrix R R K := Matrix.of fun a b => v (e b) a
def basisAt (s : Row I) : Prop := ∃ e : R → I, Picks e s ∧ LinearIndependent K (v ∘ e)

variable [Fintype R] [LinearOrder R] [LinearOrder I]

def oriented (e : R → I) := phase K (invs e) * (minor v e).det
def determinant : Seed K I := fun s =>
  if h : ∃ e : R → I, Picks e s then oriented v h.choose else 0

lemma oriented_perm {e : R → I} (he : Function.Injective e) (σ : Equiv.Perm R) :
    oriented v (e ∘ σ) = oriented v e := by
  have one : Picks σ (1 : Row R) := ⟨σ.injective, fun i => ⟨fun _ => σ.surjective i,fun _ => rfl⟩⟩
  have c : invs (e ∘ σ) = invs σ + invs e := by
    simpa [inversions,invs] using one.compose he
  have t : minor v (e ∘ σ) = (minor v e).submatrix id σ := rfl
  rw [oriented,t,Matrix.det_permute',← perm_bit,oriented,c,phase_add]
  rw [mul_mul_mul_comm,phase_sq,one_mul]

lemma oriented_equal {e f : R → I} {s : Row I} (he : Picks e s) (hf : Picks f s) :
    oriented v e = oriented v f := by
  let σ : Equiv.Perm R := he.equiv.trans hf.equiv.symm
  have t : f ∘ σ = e := funext fun r =>
    congrArg Subtype.val (hf.equiv.apply_symm_apply (he.equiv r))
  rw [← t]
  exact oriented_perm v hf.inj σ

lemma determinant_eq {s : Row I} {e : R → I} (p : Picks e s) :
    determinant v s = phase K (invs e) * (minor v e).det := by
  have h : ∃ e : R → I, Picks e s := ⟨e,p⟩
  rw [determinant,dif_pos h]
  exact oriented_equal v h.choose_spec p

lemma determinant_sorted {s : Row I} {e : R → I} (p : Picks e s) (he : StrictMono e) :
    determinant v s = (minor v e).det := by
  have h : invs e = 0 := by
    apply Eq.trans (ExteriorCost.upper_congr (g := fun _ _ => 0)
      (fun _ _ l => if_neg (he l).not_gt))
    simp [upper]
  rw [determinant_eq v p,h,phase_zero,one_mul]

omit [LinearOrder I] in
lemma minor_ne (e : R → I) :
    (minor v e).det ≠ 0 ↔ LinearIndependent K (v ∘ e) := by
  rw [← Matrix.nonsingular_iff_det_ne_zero,← Matrix.linearIndependent_col_iff]
  rfl

lemma determinant_ne (s : Row I) : determinant v s ≠ 0 ↔ basisAt v s := by
  constructor
  · intro nz
    by_cases h : ∃ e : R → I, Picks e s
    · exact ⟨_,h.choose_spec,(minor_ne ..).mp
        (right_ne_zero_of_mul (by rwa [← determinant_eq v h.choose_spec]))⟩
    exact (nz (dif_neg h)).elim
  rintro ⟨e,he,hi⟩
  rw [determinant_eq v he]
  exact mul_ne_zero (phase_ne _) ((minor_ne ..).mpr hi)

omit [LinearOrder R] [LinearOrder I] in
lemma basis_spans {s : Row I} (h : basisAt v s) : spans v := by
  obtain ⟨e,_,ind⟩ := h
  have eq := ind.span_eq_top_of_card_eq_finrank' (by simp)
  exact top_unique (eq.ge.trans (Submodule.span_mono (Set.range_comp_subset_range e v)))

omit [LinearOrder I] [LinearOrder R] [Fintype R] in
lemma chosen_ne {s : Row I} (h : basisAt v s) {i : I} (hi : s i = 1) : v i ≠ 0 := by
  obtain ⟨e,p,lin⟩ := h
  obtain ⟨r,rfl⟩ := (p.hit i).mp hi
  exact lin.ne_zero r

variable [Fintype I]

omit [LinearOrder R] [LinearOrder I] in
lemma has_basis (h : spans v) : ∃ s : Row I, basisAt v s := by
  obtain ⟨J,f,hf,sp,lin⟩ := exists_linearIndependent' K v
  let := Fintype.ofInjective f hf
  have card : Fintype.card R = Fintype.card J := by
    rw [← finrank_span_eq_card lin,sp,show Submodule.span K (Set.range v) = ⊤ from h]
    simp
  let e := Fintype.equivOfCardEq card
  let y := f ∘ e
  refine ⟨(fun i => if i ∈ Set.range y then 1 else 0), y,
    ⟨hf.comp e.injective, fun i => ?_⟩,lin.comp e e.injective⟩
  simp [Set.mem_range]

lemma spanning : determinant v ≠ 0 ↔ spans v := by
  simpa only [Function.ne_iff,Pi.zero_apply,determinant_ne] using
    (show (∃ s, basisAt v s) ↔ spans v from ⟨fun h => basis_spans v h.choose_spec,has_basis v⟩)

lemma determinant_size {s : Row I} (h : determinant v s ≠ 0) :
    hammingWeight s = Fintype.card R := by
  obtain ⟨_,e,_⟩ := (determinant_ne v s).mp h
  exact e.card

lemma nonzero_sector (k : Degree I) :
    Live (determinant v) n k ↔
      ∃ s : Sheet I n, degree s = k ∧ ∀ a, basisAt v (row s a) := by
  simp only [live_iff,determinant_ne]

lemma degree_total {k : Degree I} (h : Live (determinant v) n k) :
    ∑ i, k i = n * Fintype.card R := by
  obtain ⟨s,rfl,hs⟩ := (live_iff ..).mp h
  change (∑ i, ∑ a, (s i a).val) = _
  rw [sum_comm]
  change (∑ a, hammingWeight (row s a)) = _
  simp [fun a => determinant_size v (hs a)]

end AtgCheck.Scored
