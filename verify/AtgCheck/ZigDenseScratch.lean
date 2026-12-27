import AtgCheck.ZigDenseDuplicate

/-! A stack of temporary index buffers, all belonging to the same
allocator. A method may mutate any buffer on the stack. Popping
one restores a frame for the remaining buffers and proves that
nothing else allocated by the call is left live. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
namespace Heap
variable {k : Medium} {g : Heap K} {x : K}
variable {xs ys zs : List ℕ} {ids : ℕ → Prop}
variable {vs : List Span}

def Supplied (h : Heap K) (owner : ℕ) : Prop :=
  ∀ i, h.next ≤ i → ∀ k n, 0 < n → h.grant i owner k n = true

theorem Supplied.forward (a : h.Supplied owner) (k : Keeps i h g) : g.Supplied owner := by
  intro j hj kind n pos
  rw [k.grant]
  exact a j (k.next.trans hj) kind n pos

theorem Supplied.accepts (a : h.Supplied owner) (k : Medium) (n : ℕ) :
    h.accepts owner k n = true := by
  by_cases q : n = 0
  · simp [Heap.accepts,q]
  simp [Heap.accepts,a _ le_rfl k n (Nat.pos_of_ne_zero q)]

structure Scratch (h g : Heap K) (owner : ℕ) (vs : List Span) : Prop where
  frame : h.Returns g (fun i => i ∈ vs.map Span.id)
  fresh : ∀ v ∈ vs, h.next ≤ v.id
  owns : ∀ v ∈ vs, g.owns owner .index v
  unique : (vs.map Span.id).Nodup

namespace Scratch

theorem keeps (a : Scratch h g owner vs) : Keeps h.next h g := a.frame.keeps

theorem empty (h : Heap K) (owner : ℕ) : Scratch h h owner [] :=
  ⟨(Restored.refl h).returns.map (fun _ e => e.elim),by simp,by simp,by simp⟩

theorem finish (a : Scratch h g owner []) : h.Restored g :=
  a.frame.restored (fun _ e => (List.not_mem_nil e).elim)

theorem push (a : Scratch h g owner vs) (b : g.Fresh h' owner .index v) :
    Scratch h h' owner (v::vs) := by
  refine ⟨(a.frame.seq b.returns).map ?_,?_,?_,?_⟩
  · intro i hi
    rw [List.map_cons,List.mem_cons]
    exact hi.symm
  · intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact a.keeps.next.trans b.id.ge
    exact a.fresh w hw
  · intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact b.owns
    exact b.keeps.owns (a.owns w hw).1 (a.owns w hw)
  rw [List.map_cons,List.nodup_cons]
  refine ⟨?_,a.unique⟩
  intro he
  obtain ⟨w,hw,eq⟩ := List.mem_map.mp he
  exact (a.owns w hw).1.ne (eq.trans b.id)

theorem pop (a : Scratch h g owner (v::vs)) : Scratch h (g.retire v) owner vs := by
  have unique := a.unique
  rw [List.map_cons,List.nodup_cons] at unique
  refine ⟨(a.frame.retire (a.fresh v (.head _))).map ?_,
    fun w hw => a.fresh w (.tail v hw),?_,unique.2⟩
  · rintro i ⟨hi,ne⟩
    exact (List.mem_cons.mp hi).resolve_left ne
  intro w hw
  exact (a.owns w (.tail v hw)).retire
    (fun e => unique.1 (List.mem_map.mpr ⟨w,hw,e⟩))

theorem head (a : Scratch h g owner (v::vs)) : g.owns owner .index v := a.owns v (.head _)

theorem put (a : Scratch h g owner vs) (mem : v ∈ vs) (i x : ℕ) :
    Scratch h (g.putWord v i x) owner vs :=
  ⟨a.frame.putWord (a.fresh v mem) i x,a.fresh,a.owns,a.unique⟩

theorem overwrite (a : Scratch h g owner vs) (mem : v ∈ vs) (f : ℕ → Option ℕ) :
    Scratch h (g.overwriteWords v f) owner vs :=
  ⟨a.frame.overwriteWords (a.fresh v mem) f,a.fresh,a.owns,a.unique⟩

end Scratch
end Heap
end AtgCheck.Zig.Dense
