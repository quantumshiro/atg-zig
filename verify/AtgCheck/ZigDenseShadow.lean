import AtgCheck.ZigDenseScratch

/-! The old and new heaps can be changed in lockstep at a scratch
address. This transports a frame even if the temporary was allocated
before an output tensor and is still being used by its loop. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
namespace Heap
variable {k : Medium} {g : Heap K} {x : K}
variable {xs ys zs : List ℕ} {ids : ℕ → Prop}

theorem Keeps.retire_both (a : Keeps i h g) (v : Span) :
    Keeps i (h.retire v) (g.retire v) := by
  refine ⟨a.next,a.grant,?_⟩
  intro j hj
  obtain ⟨hs,hd,hw,hf⟩ := a.same j hj
  exact ⟨by simp only [Heap.retire,hs],hd,hw,hf⟩

theorem Keeps.put_both (a : Keeps i h g) (v : Span) (n x : ℕ) :
    Keeps i (h.putWord v n x) (g.putWord v n x) := by
  refine ⟨a.next,a.grant,?_⟩
  intro j hj
  obtain ⟨hs,hd,hw,hf⟩ := a.same j hj
  exact ⟨hs,hd,by simp only [Heap.putWord,hw],hf⟩

theorem Keeps.overwrite_both (a : Keeps i h g) (v : Span) (f : ℕ → Option ℕ) :
    Keeps i (h.overwriteWords v f) (g.overwriteWords v f) := by
  refine ⟨a.next,a.grant,?_⟩
  intro j hj
  obtain ⟨hs,hd,hw,hf⟩ := a.same j hj
  exact ⟨hs,hd,by simp only [Heap.overwriteWords,hw],hf⟩

theorem Returns.retire_both (a : Returns h g ids) (v : Span) :
    Returns (h.retire v) (g.retire v) ids := by
  refine ⟨a.keeps.retire_both v,?_⟩
  intro j hj h' hn
  apply a.live j hj h'
  intro he
  exact hn (by simp [Heap.retire,he])

theorem Returns.put_both (a : Returns h g ids) (v : Span) (n x : ℕ) :
    Returns (h.putWord v n x) (g.putWord v n x) ids :=
  ⟨a.keeps.put_both v n x,a.live⟩

theorem Returns.overwrite_both (a : Returns h g ids) (v : Span) (f : ℕ → Option ℕ) :
    Returns (h.overwriteWords v f) (g.overwriteWords v f) ids :=
  ⟨a.keeps.overwrite_both v f,a.live⟩

theorem Restored.retire_both (a : Restored h g) (v : Span) :
    Restored (h.retire v) (g.retire v) :=
  (a.returns.retire_both v).restored (fun _ h => h)

theorem Words.overwrite_other (a : h.Words v xs) (ne : v.id ≠ w.id) (f : ℕ → Option ℕ) :
    (h.overwriteWords w f).Words v xs := by
  refine ⟨a.valid,a.len,?_⟩
  intro j hj
  exact (if_neg fun he => ne he.1).trans (a.get j hj)

theorem load_retire (hv : h.valid .element v = true) (he : v.id ≠ w.id) (i : ℕ) :
    (h.retire w).load v i = h.load v i := by
  rw [load,load,valid_other hv he,hv]
  rfl

end Heap
end AtgCheck.Zig.Dense
