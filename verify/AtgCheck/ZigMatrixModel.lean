import AtgCheck.ZigMatrixClone
import AtgCheck.ZigDenseLoop

/-! A relation between heap cells and mathematical entries. The
mathematical functions are indexed by naturals and are constrained
only on the descriptor's rectangle. This avoids any padding or
inhabitance assumption on the scalar type. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {d e : Mat} {u l : ℕ} {x : K}
variable {rep : K → R → Prop} {a b : R} {X Y : ℕ → ℕ → R} {g : Heap K}

def Cell (rep : K → R → Prop) (h : Heap K) (v : Span) (i : ℕ) (a : R) : Prop :=
  ∃ x, h.load v i = .ok x ∧ rep x a

namespace Cell

theorem eq_iff : Cell Eq h v i x ↔ h.load v i = .ok x := by
  simp [Cell]

theorem valid (c : Cell rep h v i a) : h.valid .element v = true := by
  obtain ⟨_,e,_⟩ := c
  exact (Heap.load_spec e).1

theorem bound (c : Cell rep h v i a) : i < v.len := by
  obtain ⟨_,e,_⟩ := c
  exact (Heap.load_spec e).2.1

theorem advance (c : Cell rep h v i a) (keep : Heap.Keeps u h g) (hi : v.id < u) :
    Cell rep g v i a := by
  unfold Cell
  rw [keep.load hi c.valid]
  exact c

theorem move (c : Cell rep h v i a) (he : g.load w j = h.load v i) : Cell rep g w j a := by
  unfold Cell
  rw [he]
  exact c

theorem at_put (hv : h.valid .element v = true) (hi : i < v.len) (hx : rep x a) :
    Cell rep (h.put v i x) v i a := by
  refine ⟨x,?_,hx⟩
  rw [Heap.read_after_write _ _ _ _ hv hi,if_pos ⟨rfl,rfl⟩]

theorem away (c : Cell rep h v j a) (hne : j ≠ i) (x : K) :
    Cell rep (h.put v i x) v j a := by
  apply c.move
  rw [Heap.read_after_write _ _ _ _ c.valid c.bound,
    if_neg (fun e => hne (Nat.add_left_cancel e.2))]

end Cell

namespace Mat

def Entry (rep : K → R → Prop) (h : Heap K) (d : Mat) (i j : ℕ) (a : R) :=
  Cell rep h d.data (d.slot i j) a

def Entries (rep : K → R → Prop) (h : Heap K) (d : Mat) (X : ℕ → ℕ → R) : Prop :=
  ∀ i j, i < d.rows → j < d.cols → Entry rep h d i j (X i j)

structure Model (p : ℕ) (rep : K → R → Prop) (h : Heap K) (d : Mat) (X : ℕ → ℕ → R) : Prop where
  valid : Valid p h d
  entries : Entries rep h d X

namespace Entry

theorem eq_iff : Entry Eq h d i j x ↔ h.load d.data (d.slot i j) = .ok x :=
  Cell.eq_iff

theorem at_put (hd : d.Valid p h) (hi : i < d.rows) (hj : j < d.cols) (hx : rep x a) :
    Entry rep (h.put d.data (d.slot i j) x) d i j a := Cell.at_put hd.live (hd.bound hi hj) hx

theorem away (c : Entry rep h d u l a) (hj : j < d.cols) (hl : l < d.cols)
    (hne : ¬ (u = i ∧ l = j)) (x : K) :
    Entry rep (h.put d.data (d.slot i j) x) d u l a :=
  Cell.away c (fun he => hne ((Rect.unique hl hj).mp he)) x

end Entry

namespace Entries

theorem congr (c : Entries rep h d X) (he : ∀ i j, i < d.rows → j < d.cols → Y i j = X i j) :
    Entries rep h d Y := by
  intro i j hi hj
  rw [he _ _ hi hj]
  exact c _ _ hi hj

theorem put (c : Entries rep h d X) (hd : d.Valid p h) (hi : i < d.rows)
    (hj : j < d.cols) (hx : rep x (Y i j))
    (he : ∀ u l, u < d.rows → l < d.cols → ¬ (u = i ∧ l = j) → Y u l = X u l) :
    Entries rep (h.put d.data (d.slot i j) x) d Y := by
  intro u l hu hl
  by_cases same : u = i ∧ l = j
  · rcases same with ⟨rfl,rfl⟩
    exact Entry.at_put hd hi hj hx
  rw [he u l hu hl same]
  exact (c u l hu hl).away hj hl same x

theorem flat (c : Entries rep h d X) (hd : d.Valid p h) (hi : i < d.data.len) :
    Cell rep h d.data i (X (i/d.cols) (i%d.cols)) := by
  obtain ⟨hm,hn,e⟩ := Rect.split (hi.trans_eq hd.length)
  have hx := c _ _ hm hn
  unfold Entry slot at hx
  rw [e] at hx
  exact hx

end Entries

namespace Model

theorem advance (c : Model p rep h d X) (keep : Heap.Keeps u h g) (hi : d.data.id < u) :
    Model p rep g d X :=
  ⟨c.valid.advance keep hi,fun i j a b => Cell.advance (c.entries i j a b) keep hi⟩

theorem transfer (c : Model p rep h d X) (keep : Heap.Keeps h.next h g) :
    Model p rep g d X := c.advance keep c.valid.id

theorem window (c : Model p rep h d X) (hi : i < d.rows) (hj : j < d.cols) :
    Cell rep h (d.window i) j (X i j) :=
  Cell.move (c.entries _ _ hi hj) (c.valid.load_window hi hj)

theorem flat (c : Model p rep h d X) (hi : i < d.data.len) :
    Cell rep h d.data i (X (i/d.cols) (i%d.cols)) := c.entries.flat c.valid hi

end Model
end Mat
end AtgCheck.Zig.Dense
