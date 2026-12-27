import AtgCheck.ZigDenseWordFrames

/-! A duplicate occupies fresh storage and copies every index,
including from proper subwindows. Allocation failure is atomic. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
namespace Heap
variable {k : Medium} {g : Heap K} {x : K}
variable {xs ys zs : List ℕ} {ids : ℕ → Prop}

def duplicated (h : Heap K) (owner : ℕ) (v : Span) :=
  (h.reserve owner .index v.len).overwriteWords (h.fresh v.len)
    (fun i => (h.reserve owner .index v.len).words v.id (v.start+i))

theorem dupe_eq (a : h.Words v xs) (owner : ℕ) :
    h.dupe owner v =
      if h.accepts owner .index v.len then (h.duplicated owner v,.ok (h.fresh v.len))
      else (h,.error (.err .outOfMemory)) := by
  rw [dupe,alloc]
  split
  · rw [Outcome.seq_ok,if_pos]
    · rfl
    exact ⟨(a.advance (reserve_keeps ..)).valid,Or.inl (valid_id a.valid).ne'⟩
  rfl

theorem duplicate_fresh (h : Heap K) (owner : ℕ) (v : Span) :
    Fresh h (h.duplicated owner v) owner .index (h.fresh v.len) :=
  (Fresh.reserve ..).overwriteWords _

theorem Words.duplicate (a : h.Words v xs) (owner : ℕ) :
    (h.duplicated owner v).Words (h.fresh v.len) xs :=
  words_overwrite (fresh_owns ..).valid a.len _ (a.advance (reserve_keeps ..)).get

theorem Words.suffix (a : h.Words v xs) (hi : i ≤ xs.length) :
    ∃ w, v.drop i = .ok w ∧ h.Words w (xs.drop i) := by
  have le := hi.trans_eq a.len.symm
  rw [Span.drop,if_pos le]
  refine ⟨_,rfl,region a.valid rfl ?_,?_,?_⟩
  · change v.start+i + (v.len-i) ≤ v.start+v.len
    omega
  · simp [a.len]
  intro j hj
  rw [List.getElem_drop]
  change h.words v.id (v.start+i+j) = _
  rw [Nat.add_assoc]
  exact a.get _ _

end Heap
end AtgCheck.Zig.Dense
