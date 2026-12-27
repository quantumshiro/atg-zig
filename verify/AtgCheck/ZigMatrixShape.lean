import AtgCheck.ZigMatrixOpsKernel

/-! Row-major addressing, including rectangular and zero-size
matrices. Dimensions and the product must fit the target usize.
A valid input may itself be a view of a larger live block. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {d e : Mat} {u l : ℕ} {x : K}

namespace Rect

theorem end_le (hi : i < m) (n : ℕ) : i*n+n ≤ m*n := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ hi

theorem address_lt (hi : i < m) (hj : j < n) : i*n+j < m*n :=
  (Nat.add_lt_add_left hj _).trans_le (end_le hi n)

theorem quotient (i : ℕ) (hj : j < n) : (i*n+j)/n = i := by
  rw [Nat.add_comm,Nat.mul_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hj,
    Nat.zero_add]

theorem remainder (i : ℕ) (hj : j < n) : (i*n+j)%n = j := by
  rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hj]

theorem unique (hj : j < n) (hl : l < n) :
    i*n+j = u*n+l ↔ i = u ∧ j = l := by
  constructor
  · intro e
    exact ⟨by rw [← quotient i hj,e,quotient u hl],
      by rw [← remainder i hj,e,remainder u hl]⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem split (hi : i < m*n) :
    i/n < m ∧ i%n < n ∧ i/n*n+i%n = i := by
  have h : 0 < n := Nat.pos_of_ne_zero <| by
    intro hz
    rw [hz,Nat.mul_zero] at hi
    omega
  exact ⟨(Nat.div_lt_iff_lt_mul h).mpr hi,Nat.mod_lt _ h,Nat.div_add_mod' i n⟩

end Rect

namespace Mat

def slot (d : Mat) (i j : ℕ) := i*d.cols+j

def window (d : Mat) (i : ℕ) : Span :=
  ⟨d.data.id,d.data.start+i*d.cols,d.cols⟩

structure Valid (p : ℕ) (h : Heap K) (d : Mat) : Prop where
  rows : Fits p d.rows
  cols : Fits p d.cols
  size : Fits p (d.rows*d.cols)
  length : d.data.len = d.rows*d.cols
  live : h.valid .element d.data = true

namespace Valid

theorem id (hd : Valid p h d) : d.data.id < h.next := Heap.valid_id hd.live

theorem advance (hd : Valid p h d) (same : Heap.Keeps u h h') (hi : d.data.id < u) :
    Valid p h' d := ⟨hd.rows,hd.cols,hd.size,hd.length,same.valid hi hd.live⟩

theorem transfer (hd : Valid p h d) (same : Heap.Keeps h.next h h') :
    Valid p h' d := hd.advance same hd.id

theorem put (hd : Valid p h d) (v : Span) (i : ℕ) (x : K) :
    Valid p (h.put v i x) d := ⟨hd.rows,hd.cols,hd.size,hd.length,hd.live⟩

theorem offset (hd : Valid p h d) (hi : i < d.rows) : Fits p (i*d.cols) :=
  (Nat.le_add_right _ _).trans_lt ((Rect.end_le hi d.cols).trans_lt hd.size)

theorem bound (hd : Valid p h d) (hi : i < d.rows) (hj : j < d.cols) :
    d.slot i j < d.data.len := (Rect.address_lt hi hj).trans_eq hd.length.symm

theorem extent (hd : Valid p h d) (hi : i < d.rows) :
    (d.window i).start + (d.window i).len ≤ d.data.start + d.data.len := by
  change d.data.start + i*d.cols + d.cols ≤ _
  rw [Nat.add_assoc,hd.length]
  exact Nat.add_le_add_left (Rect.end_le hi _) _

theorem window (hd : Valid p h d) (hi : i < d.rows) :
    h.valid .element (d.window i) = true := Heap.region hd.live rfl (hd.extent hi)

theorem load_window (hd : Valid p h d) (hi : i < d.rows) (hj : j < d.cols) :
    h.load (d.window i) j = h.load d.data (d.slot i j) :=
  Heap.load_region hd.live rfl (hd.extent hi) (Nat.add_assoc ..) (hd.bound hi hj) hj

theorem store_window (hd : Valid p h d) (hi : i < d.rows) (hj : j < d.cols) (x : K) :
    h.store (d.window i) j x = (h.put d.data (d.slot i j) x,.ok ()) := by
  rw [Heap.store_eq (hd.window hi) hj,Heap.put_region h x
    (show (d.window i).id = d.data.id from rfl)
    (show (d.window i).start+j = d.data.start+d.slot i j from Nat.add_assoc ..)]

end Valid
end Mat
end AtgCheck.Zig.Dense
