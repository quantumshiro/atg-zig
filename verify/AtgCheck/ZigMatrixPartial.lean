import AtgCheck.ZigMatrixAdd
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Partial row-major matrix multiplication. Completed rows contain
full dot products. In the current row the left factor has been used
through k for the processed columns and through k-1 elsewhere.
This convention also handles a common dimension of zero. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e out : Mat} {g : Heap K} {allow : Stop → Prop} {P : Heap K → Mat → Prop}
variable {rep : K → R → Prop} {X Y : ℕ → ℕ → R}
variable [Ring R] {k : ℕ} {x y z : K}

def dot (X Y : ℕ → ℕ → R) (n i j : ℕ) := ∑ k ∈ Finset.range n, X i k * Y k j

theorem dot_succ (X Y : ℕ → ℕ → R) (k i j : ℕ) :
    dot X Y (k+1) i j = dot X Y k i j + X i k * Y k j :=
  Finset.sum_range_succ _ _

def finished (X Y : ℕ → ℕ → R) (n i u v : ℕ) :=
  if u < i then dot X Y n u v else 0

def rowSum (X Y : ℕ → ℕ → R) (n i k u v : ℕ) :=
  if u = i then dot X Y k i v else finished X Y n i u v

def partialRow (X Y : ℕ → ℕ → R) (n i k j u v : ℕ) :=
  if u = i ∧ v < j then dot X Y (k+1) i v else rowSum X Y n i k u v

def Grid (p : ℕ) (h : Heap K) (owner m n : ℕ) (out : Mat) (rep : K → R → Prop)
    (X : ℕ → ℕ → R) (g : Heap K) : Prop :=
  ResultOf p h owner m n (Elements rep X) g out

omit [Ring R] in
theorem Grid.congr (q : Grid p h owner m n out rep X g)
    (eq : ∀ u v, u < m → v < n → Y u v = X u v) :
    Grid p h owner m n out rep Y g :=
  ⟨q.1,Mat.Entries.congr q.2
    (fun u v hu hv => eq u v (hu.trans_eq q.1.rows) (hv.trans_eq q.1.cols))⟩

def Rows (p : ℕ) (h : Heap K) (owner : ℕ) (d e out : Mat)
    (rep : K → R → Prop) (X Y : ℕ → ℕ → R) (i : ℕ) :=
  Grid p h owner d.rows e.cols out rep (finished X Y d.cols i)

def Row (p : ℕ) (h : Heap K) (owner : ℕ) (d e out : Mat)
    (rep : K → R → Prop) (X Y : ℕ → ℕ → R) (i k : ℕ) :=
  Grid p h owner d.rows e.cols out rep (rowSum X Y d.cols i k)

def Terms (p : ℕ) (h : Heap K) (owner : ℕ) (d e out : Mat)
    (rep : K → R → Prop) (X Y : ℕ → ℕ → R) (i k j : ℕ) :=
  Grid p h owner d.rows e.cols out rep (partialRow X Y d.cols i k j)

theorem start_row (s : Rows p h owner d e out rep X Y i g) :
    Row p h owner d e out rep X Y i 0 g := by
  apply s.congr
  intro u v _ _
  by_cases he : u = i <;> simp [rowSum,he,dot,finished]

theorem finish_row (s : Row p h owner d e out rep X Y i d.cols g) :
    Rows p h owner d e out rep X Y (i+1) g := by
  apply s.congr
  intro u v _ _
  by_cases he : u = i
  · simp [he,rowSum,finished]
  unfold rowSum finished
  split_ifs <;> first | rfl | omega

theorem skip_row_term (s : Row p h owner d e out rep X Y i k g) (zero : X i k = 0) :
    Row p h owner d e out rep X Y i (k+1) g := by
  apply s.congr
  intros
  simp [rowSum,dot_succ,zero]

theorem start_terms (s : Row p h owner d e out rep X Y i k g) :
    Terms p h owner d e out rep X Y i k 0 g :=
  s.congr (by intros; simp [partialRow])

theorem finish_terms (s : Terms p h owner d e out rep X Y i k e.cols g) :
    Row p h owner d e out rep X Y i (k+1) g := by
  apply s.congr
  intro u v _ hv
  by_cases he : u = i <;> simp [rowSum,partialRow,he,hv]

theorem current_dot (s : Terms p h owner d e out rep X Y i k j g)
    (hi : i < d.rows) (hj : j < e.cols) :
    Mat.Entry rep g out i j (dot X Y k i j) := by
  have value := s.2 i j (hi.trans_eq s.1.rows.symm) (hj.trans_eq s.1.cols.symm)
  simpa [partialRow,rowSum] using value

theorem next_dot (s : Terms p h owner d e out rep X Y i k j g)
    (hi : i < d.rows) (hj : j < e.cols) (hx : rep z (dot X Y k i j + X i k * Y k j)) :
    Terms p h owner d e out rep X Y i k (j+1) (g.put out.data (out.slot i j) z) := by
  refine ⟨s.1.put _ _,?_⟩
  apply Mat.Entries.put s.2 s.1.shape (hi.trans_eq s.1.rows.symm) (hj.trans_eq s.1.cols.symm)
  · simpa [partialRow,dot_succ] using hx
  intro u v _ _ hne
  unfold partialRow
  split_ifs <;> first | rfl | omega

end Mtx
end AtgCheck.Zig.Dense
