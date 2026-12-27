import AtgCheck.ZigDenseHeap

/-! Ownership, freshness and preservation of caller allocations.
These lemmas include the allocation table, the allocator oracle
and all three sorts of payload. The entries of retired allocations
are inaccessible even if an old record still holds their address. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
namespace Heap
variable {k : Medium} {g : Heap K} {x : K}

theorem owns.valid (hown : h.owns owner k v) : h.valid k v = true := by
  simp [Heap.valid,hown.1,hown.2.1,hown.2.2]

theorem valid_id (hv : h.valid k v = true) : v.id < h.next :=
  of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hv).1

theorem owns.free (hown : h.owns owner k v) :
    h.free owner k v = (h.retire v,.ok ()) := if_pos hown

theorem valid_retire (h : Heap K) (k : Medium) (hv : v.id = w.id) :
    (h.retire v).valid k w = false := by
  simp [valid,retire,hv]

theorem no_use_after_free (h : Heap K) (hv : v.id = w.id) (i : ℕ) :
    (h.retire v).load w i = .error (.trap .outOfBounds) := by
  simp [load,valid_retire _ _ hv]

theorem fresh_owns (h : Heap K) (owner : ℕ) (k : Medium) (n : ℕ) :
    (h.reserve owner k n).owns owner k (h.fresh n) := by
  simp [owns,reserve,fresh]

theorem fresh_uninitialized (h : Heap K) (owner : ℕ) (hi : i < n) :
    (h.reserve owner .element n).load (h.fresh n) i = .error (.trap .uninitialized) := by
  rw [load,if_pos ⟨(fresh_owns ..).valid,hi⟩]
  simp [reserve,fresh]

def Same (h g : Heap K) (id : ℕ) : Prop :=
  g.table id = h.table id ∧ g.data id = h.data id ∧
    g.words id = h.words id ∧ g.flags id = h.flags id

structure Keeps (b : ℕ) (h g : Heap K) : Prop where
  next : h.next ≤ g.next
  grant : g.grant = h.grant
  same : ∀ i, i < b → h.Same g i

namespace Keeps
variable {b c : ℕ}

theorem refl (b : ℕ) (h : Heap K) : Keeps b h h :=
  ⟨le_rfl,rfl,fun _ _ => ⟨rfl,rfl,rfl,rfl⟩⟩

theorem trans (a : Keeps b h g) (d : Keeps b g h') : Keeps b h h' := by
  refine ⟨a.next.trans d.next,d.grant.trans a.grant,?_⟩
  intro i hi
  obtain ⟨e,f,r,s⟩ := a.same i hi
  obtain ⟨e',f',r',s'⟩ := d.same i hi
  exact ⟨e'.trans e,f'.trans f,r'.trans r,s'.trans s⟩

theorem weaken (a : Keeps b h g) (hc : c ≤ b) : Keeps c h g :=
  ⟨a.next,a.grant,fun i hi => a.same i (hi.trans_le hc)⟩

theorem owns (a : Keeps b h g) (hi : v.id < b) (ho : h.owns owner k v) :
    g.owns owner k v :=
  ⟨ho.1.trans_le a.next,(a.same _ hi).1.trans ho.2.1,ho.2.2⟩

theorem valid (a : Keeps b h g) (hi : v.id < b) (hv : h.valid k v = true) :
    g.valid k v = true := by
  have hh := valid_id hv
  rw [Heap.valid,(a.same _ hi).1,decide_eq_true (hh.trans_le a.next)]
  exact (Bool.and_eq_true _ _).mpr ⟨rfl, (Bool.and_eq_true _ _ |>.mp hv).2⟩

theorem load (a : Keeps b h g) (hi : v.id < b) (hv : h.valid .element v = true) (j : ℕ) :
    g.load v j = h.load v j := by
  rw [Heap.load,Heap.load,a.valid hi hv,hv,(a.same _ hi).2.1]

end Keeps

theorem reserve_keeps (h : Heap K) (a : ℕ) (k : Medium) (len : ℕ) :
    Keeps h.next h (h.reserve a k len) := by
  refine ⟨Nat.le_succ _,rfl,?_⟩
  intro i hi
  simp [Same,reserve,hi.ne]

theorem retire_keeps (h : Heap K) (v : Span) : Keeps v.id h (h.retire v) := by
  refine ⟨le_rfl,rfl,?_⟩
  intro i hi
  simp [Same,retire,hi.ne]

theorem replace_keeps (h : Heap K) (id : ℕ) (f : ℕ → Option K) :
    Keeps id h (h.replace id f) := by
  refine ⟨le_rfl,rfl,?_⟩
  intro i hi
  simp [Same,replace,hi.ne]

theorem put_keeps (h : Heap K) (v : Span) (i : ℕ) (x : K) : Keeps v.id h (h.put v i x) :=
  replace_keeps _ _ _

theorem overwrite_keeps (h : Heap K) (v : Span) (f : ℕ → Option K) :
    Keeps v.id h (h.overwrite v f) := replace_keeps _ _ _

theorem region (hv : h.valid k v = true) (h₁ : w.id = v.id)
    (h₂ : w.start + w.len ≤ v.start + v.len) : h.valid k w = true := by
  have hl := valid_id hv
  simp only [valid,h₁,hl,decide_true,Bool.true_and] at hv ⊢
  cases e : h.table v.id with
  | none => simp [e] at hv
  | some a =>
    rw [e] at hv
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hv ⊢
    exact ⟨hv.1,h₂.trans hv.2⟩

end Heap
end AtgCheck.Zig.Dense
