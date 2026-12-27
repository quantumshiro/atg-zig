import AtgCheck.ZigDenseReturns

/-! Frame and read laws for mutable dimension and coordinate blocks. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
namespace Heap
variable {k : Medium} {g : Heap K} {x : K}
variable {xs ys zs : List ℕ} {ids : ℕ → Prop}

theorem putWord_keeps (h : Heap K) (v : Span) (i x : ℕ) : Keeps v.id h (h.putWord v i x) := by
  refine ⟨le_rfl,rfl,?_⟩
  intro j hj
  simp [Same,putWord,hj.ne]

theorem overwriteWords_keeps (h : Heap K) (v : Span) (f : ℕ → Option ℕ) :
    Keeps v.id h (h.overwriteWords v f) := by
  refine ⟨le_rfl,rfl,?_⟩
  intro j hj
  simp [Same,overwriteWords,hj.ne]

theorem Returns.putWord (a : Returns h g ids) (fresh : h.next ≤ v.id) (i x : ℕ) :
    Returns h (g.putWord v i x) ids :=
  ⟨a.keeps.trans ((putWord_keeps g v i x).weaken fresh),a.live⟩

theorem Returns.overwriteWords (a : Returns h g ids) (fresh : h.next ≤ v.id) (f : ℕ → Option ℕ) :
    Returns h (g.overwriteWords v f) ids :=
  ⟨a.keeps.trans ((overwriteWords_keeps g v f).weaken fresh),a.live⟩

theorem Fresh.putWord (a : Fresh h g owner k v) (i x : ℕ) :
    Fresh h (g.putWord v i x) owner k v :=
  ⟨(a.returns.putWord a.id.ge i x).keeps,a.next,a.id,a.owns⟩

theorem Fresh.overwriteWords (a : Fresh h g owner k v) (f : ℕ → Option ℕ) :
    Fresh h (g.overwriteWords v f) owner k v :=
  ⟨(a.returns.overwriteWords a.id.ge f).keeps,a.next,a.id,a.owns⟩

theorem Words.retire (a : h.Words v xs) (ne : v.id ≠ w.id) :
    (h.retire w).Words v xs :=
  ⟨valid_other a.valid ne,a.len,a.get⟩

theorem Words.advance (a : h.Words v xs) (keep : Keeps h.next h g) : g.Words v xs :=
  a.transfer keep (valid_id a.valid)

theorem Words.other (a : h.Words v xs) (ne : v.id ≠ w.id) (i t : ℕ) :
    (h.putWord w i t).Words v xs := by
  refine ⟨a.valid,a.len,?_⟩
  intro j hj
  exact (if_neg fun he => ne he.1).trans (a.get j hj)

theorem storeWord_eq (hv : h.valid .index v = true) (hi : i < v.len) (t : ℕ) :
    h.storeWord v i t = (h.putWord v i t,.ok ()) := if_pos ⟨hv,hi⟩

theorem Words.putWord (a : h.Words v xs) (i t : ℕ) :
    (h.putWord v i t).Words v (xs.set i t) := by
  refine ⟨a.valid,by rw [List.length_set,a.len],?_⟩
  intro j hj
  have hj' : j < xs.length := by simpa using hj
  by_cases e : i = j
  · subst j
    simp [Heap.putWord]
  simp only [List.getElem_set,e,if_false]
  exact (if_neg fun he => e (Nat.add_left_cancel he.2.symm)).trans (a.get j hj')

theorem words_overwrite (hv : h.valid .index v = true) (hl : v.len = xs.length)
    (f : ℕ → Option ℕ) (hf : ∀ i, (hi : i < xs.length) → f i = some xs[i]) :
    (h.overwriteWords v f).Words v xs := by
  refine ⟨hv,hl,?_⟩
  intro i hi
  refine (if_pos (show v.id = v.id ∧ v.start ≤ v.start+i ∧
    v.start+i < v.start+v.len by omega)).trans ?_
  rw [Nat.add_sub_cancel_left,hf i hi]

theorem words_fill (hv : h.valid .index v = true) (t : ℕ) :
    (h.overwriteWords v (fun _ => some t)).Words v (List.replicate v.len t) :=
  words_overwrite hv (by simp) _ (fun _ _ => by simp)

end Heap
end AtgCheck.Zig.Dense
