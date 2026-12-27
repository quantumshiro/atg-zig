import AtgCheck.ZigMatrixMultiply
import AtgCheck.ZigMatrixWritten

/-! Kronecker-product indexing. An invariant tracks the four nested
indices in the execution order. Translating them to physical row
and column coordinates is bijective on every nonempty rectangle.
Empty factors require no special indexing convention. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e out : Mat} {g : Heap K} {allow : Stop → Prop} {P : Heap K → Mat → Prop}
variable {rep : K → R → Prop} {X Y : ℕ → ℕ → R}
variable [Ring R] {k : ℕ} {x y z : K}
variable {l q : ℕ}

def kron (m n : ℕ) (X Y : ℕ → ℕ → R) (r c : ℕ) :=
  X (r/m) (c/n) * Y (r%m) (c%n)

def earlier (e : Mat) (i j l q r c : ℕ) : Prop :=
  r/e.rows < i ∨ r/e.rows = i ∧
    (c/e.cols < j ∨ c/e.cols = j ∧
      (r%e.rows < l ∨ r%e.rows = l ∧ c%e.cols < q))

def Blocks (p : ℕ) (h : Heap K) (owner : ℕ) (d e out : Mat)
    (rep : K → R → Prop) (X Y : ℕ → ℕ → R) (i j l q : ℕ) :=
  Written p h owner (d.rows*e.rows) (d.cols*e.cols) out rep
    (kron e.rows e.cols X Y) (earlier e i j l q)

abbrev BlockFailed (p : ℕ) (h : Heap K) (owner : ℕ) (d e out : Mat) (allow : Stop → Prop) :=
  Stopped p h owner (d.rows*e.rows) (d.cols*e.cols) out allow

namespace Blocks

theorem start (a : Ready p h g owner (d.rows*e.rows) (d.cols*e.cols) out) :
    Blocks p h owner d e out rep X Y 0 0 0 0 g :=
  Written.start a (by intro r c _ _; simp [earlier])

theorem put (b : Blocks p h owner d e out rep X Y i j l q g)
    (hi : i < d.rows) (hj : j < d.cols) (hl : l < e.rows) (hq : q < e.cols)
    (hz : rep z (X i j * Y l q)) :
    Blocks p h owner d e out rep X Y i j l (q+1)
      (g.put out.data (out.slot (i*e.rows+l) (j*e.cols+q)) z) := by
  apply Written.put b (Rect.address_lt hi hl) (Rect.address_lt hj hq)
  · simpa only [kron,Rect.quotient i hl,Rect.quotient j hq,Rect.remainder i hl,
      Rect.remainder j hq] using hz
  intro r c hr hc next notAt
  by_cases same : r/e.rows = i ∧ c/e.cols = j ∧ r%e.rows = l ∧ c%e.cols = q
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := same
    exact (notAt ⟨by rw [← h₁,← h₃]; exact (Rect.split hr).2.2.symm,
      by rw [← h₂,← h₄]; exact (Rect.split hc).2.2.symm⟩).elim
  unfold earlier at next ⊢
  omega

theorem next_right_row (b : Blocks p h owner d e out rep X Y i j l e.cols g) :
    Blocks p h owner d e out rep X Y i j (l+1) 0 g := by
  apply b.restrict
  intro r c _ hc next
  have hq := (Rect.split hc).2.1
  unfold earlier at next ⊢
  omega

theorem next_left_col (b : Blocks p h owner d e out rep X Y i j e.rows 0 g) :
    Blocks p h owner d e out rep X Y i (j+1) 0 0 g := by
  apply b.restrict
  intro r c hr _ next
  have hl := (Rect.split hr).2.1
  unfold earlier at next ⊢
  omega

theorem next_left_row (b : Blocks p h owner d e out rep X Y i d.cols 0 0 g) :
    Blocks p h owner d e out rep X Y (i+1) 0 0 0 g := by
  apply b.restrict
  intro r c _ hc next
  have hj := (Rect.split hc).1
  simp [earlier] at next
  exact (lt_or_eq_of_le (Nat.le_of_lt_succ next)).elim Or.inl
    (fun eq => Or.inr ⟨eq,Or.inl hj⟩)

theorem complete (b : Blocks p h owner d e out rep X Y d.rows 0 0 0 g) :
    ResultOf p h owner (d.rows*e.rows) (d.cols*e.cols)
      (Elements rep (kron e.rows e.cols X Y)) g out :=
  b.finish (fun _ _ hr _ => Or.inl (Rect.split hr).1)

end Blocks
end Mtx
end AtgCheck.Zig.Dense
