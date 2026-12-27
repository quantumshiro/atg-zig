import AtgCheck.ZigDenseFrame

/-! Exact read-after-write laws. Two windows can overlap. The
condition for observing a write is equality of the allocation
identifier and the translated offset. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
namespace Heap
variable {k : Medium} {g : Heap K} {x : K}

theorem load_eq (hv : h.valid .element v = true) (hi : i < v.len) :
    h.load v i = .ok x ↔ h.data v.id (v.start+i) = some x := by
  rw [load,if_pos ⟨hv,hi⟩]
  cases h.data v.id (v.start+i) <;> simp

theorem load_spec (hx : h.load v i = .ok x) :
    h.valid .element v = true ∧ i < v.len ∧ h.data v.id (v.start+i) = some x := by
  unfold load at hx
  split at hx
  · rename_i hi
    exact ⟨hi.1,hi.2,(load_eq hi.1 hi.2).mp (by rw [load,if_pos hi]; exact hx)⟩
  contradiction

theorem store_eq (hv : h.valid .element v = true) (hi : i < v.len) (x : K) :
    h.store v i x = (h.put v i x,.ok ()) := if_pos ⟨hv,hi⟩

theorem cell_put (h : Heap K) (v : Span) (i : ℕ) (x : K) (id j : ℕ) :
    (h.put v i x).data id j =
      if id = v.id ∧ j = v.start+i then some x else h.data id j := by
  by_cases hi : id = v.id <;> simp [put,replace,hi]

theorem cell_overwrite (h : Heap K) (v : Span) (f : ℕ → Option K) (id j : ℕ) :
    (h.overwrite v f).data id j =
      if id = v.id ∧ v.start ≤ j ∧ j < v.start + v.len then f (j-v.start)
      else h.data id j := by
  by_cases hi : id = v.id <;> simp [overwrite,replace,hi]

theorem read_after_write (h : Heap K) (v : Span) (i : ℕ) (x : K)
    (hw : h.valid .element w = true) (hj : j < w.len) :
    (h.put v i x).load w j =
      if w.id = v.id ∧ w.start+j = v.start+i then .ok x else h.load w j := by
  have h' : (h.put v i x).valid .element w = true := hw
  simp only [load,h',hw,hj,and_self,if_true,cell_put]
  by_cases e : w.id = v.id ∧ w.start+j = v.start+i <;> simp [e]

theorem load_overwrite (hv : h.valid .element v = true)
    (hi : i < v.len) (f : ℕ → Option K) :
    (h.overwrite v f).load v i =
      match f i with
      | none => .error (.trap .uninitialized)
      | some x => .ok x := by
  rw [load,if_pos ⟨show (h.overwrite v f).valid .element v = true from hv,hi⟩,
    cell_overwrite,if_pos ⟨rfl,by omega,by omega⟩,Nat.add_sub_cancel_left]
  cases f i <;> rfl

theorem load_copied (hd : h.valid .element v = true) (hs : h.valid .element w = true)
    (he : v.len = w.len) (hi : i < v.len) : (h.copied v w).load v i = h.load w i := by
  rw [copied,load_overwrite hd hi,load,if_pos ⟨hs,hi.trans_eq he⟩]
  cases h.data w.id (w.start+i) <;> rfl

theorem load_fill (hv : h.valid .element v = true) (hi : i < v.len) (x : K) :
    (h.overwrite v (fun _ => some x)).load v i = .ok x := by
  rw [load_overwrite hv hi]

theorem fill_eq (hv : h.valid .element v = true) (x : K) :
    h.fill v x = (h.overwrite v (fun _ => some x),.ok ()) := if_pos hv

theorem copy_eq (hd : h.valid .element v = true) (hs : h.valid .element w = true)
    (he : v.len = w.len) (hsplit : v.separate w) :
    h.copy v w = (h.copied v w,.ok ()) := by
  rw [copy,if_neg (not_not.mpr he),if_pos ⟨hd,hs,hsplit⟩]

theorem load_region (hv : h.valid .element v = true) (h₁ : w.id = v.id)
    (h₂ : w.start + w.len ≤ v.start + v.len) (h₃ : w.start+j = v.start+i)
    (hi : i < v.len) (hj : j < w.len) : h.load w j = h.load v i := by
  rw [load,if_pos ⟨region hv h₁ h₂,hj⟩,load,if_pos ⟨hv,hi⟩,h₁,h₃]

theorem put_region (h : Heap K) (x : K) (h₁ : w.id = v.id) (h₂ : w.start+j = v.start+i) :
    h.put w j x = h.put v i x := by
  rw [put,put,h₁,h₂]

end Heap
end AtgCheck.Zig.Dense
