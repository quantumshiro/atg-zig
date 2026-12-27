import AtgCheck.ZigDenseRules

/-! Effectful correctness contracts. Errors require preservation of
every pre-existing block and release of all temporaries allocated
by the call. The abstract allocation frontier need not rewind. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}

namespace Heap

structure Restored (h g : Heap K) : Prop where
  keeps : Keeps h.next h g
  clean : ∀ i, h.next ≤ i → i < g.next → g.table i = none

theorem Restored.refl (h : Heap K) : Restored h h :=
  ⟨Keeps.refl _ _,fun _ lo hi => False.elim (hi.not_ge lo)⟩

theorem Restored.trans {g : Heap K} (a : Restored h g) (b : Restored g h') : Restored h h' := by
  refine ⟨a.keeps.trans (b.keeps.weaken a.keeps.next),?_⟩
  intro i lo hi
  rcases lt_or_ge i g.next with hl | hl
  · exact (b.keeps.same i hl).1.trans (a.clean i lo hl)
  exact b.clean i hl hi

structure Fresh (h g : Heap K) (owner : ℕ) (kind : Medium) (v : Span) : Prop where
  keeps : Keeps h.next h g
  next : g.next = h.next+1
  id : v.id = h.next
  owns : g.owns owner kind v

namespace Fresh
variable {g : Heap K} {kind : Medium}

theorem reserve (h : Heap K) (owner : ℕ) (kind : Medium) (len : ℕ) :
    Fresh h (h.reserve owner kind len) owner kind (h.fresh len) :=
  ⟨reserve_keeps ..,rfl,rfl,fresh_owns ..⟩

theorem retire (hf : Fresh h g owner kind v) : Restored h (g.retire v) := by
  have hb := hf.next
  have hi := hf.id
  refine ⟨hf.keeps.trans ((retire_keeps g v).weaken hi.ge),?_⟩
  intro i lo hlt
  change i < g.next at hlt
  exact if_pos (show i = v.id by omega)

theorem replace (hf : Fresh h g owner kind v) (f : ℕ → Option K) :
    Fresh h (g.replace v.id f) owner kind v :=
  ⟨hf.keeps.trans ((replace_keeps g v.id f).weaken hf.id.ge),hf.next,hf.id,
    ⟨hf.owns.1,hf.owns.2.1,hf.owns.2.2⟩⟩

theorem put (hf : Fresh h g owner kind v) (i : ℕ) (x : K) :
    Fresh h (g.put v i x) owner kind v := hf.replace _

theorem overwrite (hf : Fresh h g owner kind v) (f : ℕ → Option K) :
    Fresh h (g.overwrite v f) owner kind v := hf.replace _

end Fresh
end Heap

def Clean (h : Heap K) (allow : Stop → Prop) (post : Heap K → A → Prop) (y : Outcome K A) : Prop :=
  match y.2 with
  | .ok x => post y.1 x
  | .error e => allow e ∧ h.Restored y.1

namespace Clean
variable {allow : Stop → Prop} {post : Heap K → A → Prop} {out : Outcome K A}
  {x : A} {e : Stop} {larger : Stop → Prop} {post' : Heap K → A → Prop}

theorem success (q : Clean h allow post out) (ho : out.2 = .ok x) : post out.1 x := by
  unfold Clean at q
  rw [ho] at q
  exact q

theorem failure (q : Clean h allow post out) (ho : out.2 = .error e) :
    allow e ∧ h.Restored out.1 := by
  unfold Clean at q
  rw [ho] at q
  exact q

theorem total (q : Clean h Family.Never post out) : ∃ x, out.2 = .ok x ∧ post out.1 x := by
  cases ho : out.2 with
  | ok x => exact ⟨x,rfl,q.success ho⟩
  | error => exact False.elim (q.failure ho).1

theorem map (q : Clean h allow post out) (inc : ∀ e, allow e → larger e)
    (push : ∀ g x, post g x → post' g x) : Clean h larger post' out := by
  unfold Clean
  cases ho : out.2 with
  | ok x => exact push out.1 x (q.success ho)
  | error e => exact ⟨inc e (q.failure ho).1,(q.failure ho).2⟩

end Clean
end AtgCheck.Zig.Dense
