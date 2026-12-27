import AtgCheck.ZigMatrixKronecker
import AtgCheck.ZigMatrixIdentity
import AtgCheck.ZigMatrixSubmatrix
import AtgCheck.ZigMatrixSwap
import AtgCheck.ZigMatrixTranspose
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! A finite matrix interface in Mathlib notation. The natural-index
model is used only on the requested rectangle. Consequently its
off-rectangle extension cannot affect a successful call. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e out : Mat} {g : Heap K} {allow : Stop → Prop} {P : Heap K → Mat → Prop}
variable {rep : K → R → Prop} {X Y : ℕ → ℕ → R}
variable {k l u t : ℕ} [Ring R]

abbrev Table (m n : ℕ) (R : Type) := Matrix (Fin m) (Fin n) R

def coeff (A : Table m n R) (i j : ℕ) : R :=
  if hi : i < m then if hj : j < n then A ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

theorem coeff_eq (A : Table m n R) (hi : i < m) (hj : j < n) :
    coeff A i j = A ⟨i,hi⟩ ⟨j,hj⟩ := by rw [coeff,dif_pos hi,dif_pos hj]

@[simp] theorem coeff_fin (A : Table m n R) (i : Fin m) (j : Fin n) :
    coeff A i.val j.val = A i j := coeff_eq A i.isLt j.isLt

structure Represents (p : ℕ) (rep : K → R → Prop) (h : Heap K) (d : Mat)
    (A : Table m n R) : Prop where
  rows : d.rows = m
  cols : d.cols = n
  model : Mat.Model p rep h d (coeff A)

abbrev Computes (p : ℕ) (h : Heap K) (owner : ℕ) (allow : Stop → Prop)
    (rep : K → R → Prop) (A : Table m n R) :=
  Produces p h owner m n allow (Elements rep (coeff A))

namespace Represents
variable {F : Table m n R}

theorem entry (a : Represents p rep h d F) (i : Fin m) (j : Fin n) :
    Mat.Entry rep h d i j (F i j) := by
  rw [← coeff_fin F i j]
  exact a.model.entries _ _ (i.isLt.trans_eq a.rows.symm) (j.isLt.trans_eq a.cols.symm)

theorem transfer (a : Represents p rep h d F) (keep : Heap.Keeps h.next h g) :
    Represents p rep g d F := ⟨a.rows,a.cols,a.model.transfer keep⟩

theorem of_entries (hr : d.rows = m) (hc : d.cols = n) (hd : d.Valid p h)
    (read : ∀ i : Fin m, ∀ j : Fin n, Mat.Entry rep h d i j (F i j)) :
    Represents p rep h d F := by
  refine ⟨hr,hc,hd,?_⟩
  intro i j hi hj
  rw [coeff_eq F (hi.trans_eq hr) (hj.trans_eq hc)]
  exact read ⟨i,hi.trans_eq hr⟩ ⟨j,hj.trans_eq hc⟩

end Represents

namespace Computes
variable {F : Table m n R} {result : Outcome K Mat}

theorem success (q : Computes p h owner allow rep F result) (ho : result.2 = .ok d) :
    Represents p rep result.1 d F ∧ h.Fresh result.1 owner .element d.data ∧ d.allocator = owner := by
  obtain ⟨ready,entries⟩ := Produces.success q ho
  exact ⟨⟨ready.rows,ready.cols,ready.shape,entries⟩,ready.fresh,ready.allocated⟩

theorem total (q : Computes p h owner Family.Never rep F result)
    (hsize : Fits p (m*n)) (ha : h.accepts owner .element (m*n) = true) :
    ∃ d, result.2 = .ok d ∧ Represents p rep result.1 d F ∧
      h.Fresh result.1 owner .element d.data ∧ d.allocator = owner := by
  obtain ⟨d,hd,_⟩ := Produces.complete q hsize ha
  exact ⟨d,hd,success q hd⟩

theorem lift (q : Produces p h owner m n allow (Elements rep X) result)
    (eq : ∀ i : Fin m, ∀ j : Fin n, F i j = X i j) : Computes p h owner allow rep F result := by
  apply q.map
  intro g out ready cells
  apply Mat.Entries.congr cells
  intro i j hi hj
  rw [coeff_eq _ (hi.trans_eq ready.rows) (hj.trans_eq ready.cols)]
  exact eq _ _

end Computes

theorem dot_apply (F : Table m k R) (G : Table k n R) (i : Fin m) (j : Fin n) :
    (F * G) i j = dot (coeff F) (coeff G) k i j := by
  rw [Matrix.mul_apply,dot,← Fin.sum_univ_eq_sum_range]
  simp

def tensorProduct (F : Table m n R) (G : Table k l R) : Table (m*k) (n*l) R :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kronecker F G)

theorem kron_apply (F : Table m n R) (G : Table k l R) (i : Fin (m*k)) (j : Fin (n*l)) :
    tensorProduct F G i j = kron k l (coeff F) (coeff G) i j := by
  change F i.divNat j.divNat * G i.modNat j.modNat =
    coeff F i.divNat.val j.divNat.val * coeff G i.modNat.val j.modNat.val
  simp only [coeff_fin]

end Mtx
end AtgCheck.Zig.Dense
