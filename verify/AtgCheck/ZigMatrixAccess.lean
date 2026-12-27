import AtgCheck.ZigMatrixRow

/-! Exact address translation and all bounds checks for get and set.
The proof covers arbitrary starting contents, including an
uninitialized element. The update law quantifies over all live
observing windows, including those aliasing the input. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e : Mat}

def readResult (h : Heap K) (d : Mat) (i j : ℕ) : Result K :=
  if i < d.rows ∧ j < d.cols then h.load d.data (d.slot i j)
  else .error (.trap .outOfBounds)

def writeResult (h : Heap K) (d : Mat) (i j : ℕ) (x : K) : Outcome K Unit :=
  if i < d.rows ∧ j < d.cols then (h.put d.data (d.slot i j) x,.ok ())
  else (h,.error (.trap .outOfBounds))

def GetCorrect (proc : Method IJ .item) : Prop :=
  ∀ {K : Type} p fuel (f : Links K) (h : Heap K) (d : Mat) (i j : ℕ),
    d.Valid p h → proc.run p fuel (withRow p fuel f) (d,i,j,()) h = (h,readResult h d i j)

theorem get_correct : GetCorrect get := by
  intro K p fuel f h d i j hd
  simp only [get,Method.run,Code.run_ret,Term.eval,Slot.get,ok_bind,Binary.eval,linked_row fuel f hd]
  by_cases hi : i < d.rows
  · rw [if_pos hi,ok_bind]
    by_cases hj : j < d.cols
    · rw [hd.load_window hi hj,readResult,if_pos ⟨hi,hj⟩]
    have hb : ¬ j < (d.window i).len := hj
    simp [readResult,Heap.load,hj,hb]
  simp [readResult,hi,err_bind]

def SetCorrect (proc : Method IJX .unit) : Prop :=
  ∀ {K : Type} p fuel (f : Links K) (h : Heap K) (d : Mat) (i j : ℕ) (x : K),
    d.Valid p h → proc.run p fuel (withRow p fuel f) (d,i,j,x,()) h = writeResult h d i j x

theorem set_correct : SetCorrect set := by
  intro K p fuel f h d i j x hd
  simp only [set,Method.run,Code.run_write,Write.eval,Term.eval,Slot.get,ok_bind,Binary.eval,
    linked_row fuel f hd,Code.run_done]
  by_cases hi : i < d.rows
  · rw [if_pos hi,ok_bind]
    by_cases hj : j < d.cols
    · rw [writeResult,if_pos ⟨hi,hj⟩]
      change Outcome.seq (h.store (d.window i) j x) _ = _
      rw [hd.store_window hi hj x]
      rfl
    have hb : ¬ j < (d.window i).len := hj
    rw [writeResult,if_neg (fun q => hj q.2)]
    change Outcome.seq (h.store (d.window i) j x) _ = _
    rw [Heap.store,if_neg (fun q => hb q.2)]
    rfl
  rw [if_neg hi,writeResult,if_neg (fun q => hi q.1)]
  rfl

def withAccess (p fuel : ℕ) (f : Links K) : Links K :=
  { withRow p fuel f with
    get := fun h d i j => (get.run p fuel (withRow p fuel f) (d,i,j,()) h).2
    set := fun d i j x => set.run p fuel (withRow p fuel f) (d,i,j,x,()) }

theorem linked_get (fuel : ℕ) (f : Links K) (hd : d.Valid p h)
    (hi : i < d.rows) (hj : j < d.cols) :
    (withAccess p fuel f).get h d i j = h.load d.data (d.slot i j) := by
  have e := congrArg Prod.snd (get_correct p fuel f h d i j hd)
  rw [readResult,if_pos ⟨hi,hj⟩] at e
  exact e

theorem linked_set (fuel : ℕ) (f : Links K) (hd : d.Valid p h)
    (hi : i < d.rows) (hj : j < d.cols) (x : K) :
    (withAccess p fuel f).set d i j x h = (h.put d.data (d.slot i j) x,.ok ()) :=
  (set_correct p fuel f h d i j x hd).trans (if_pos ⟨hi,hj⟩)

theorem observes_write (fuel : ℕ) (f : Links K) (hd : d.Valid p h)
    (hi : i < d.rows) (hj : j < d.cols) (x : K)
    (hv : h.valid .element v = true) {u : ℕ} (hu : u < v.len) :
    ((withAccess p fuel f).set d i j x h).1.load v u =
      if v.id = d.data.id ∧ v.start+u = d.data.start+d.slot i j then .ok x
      else h.load v u := by
  rw [linked_set fuel f hd hi hj]
  exact Heap.read_after_write _ _ _ _ hv hu

end Mtx
end AtgCheck.Zig.Dense
