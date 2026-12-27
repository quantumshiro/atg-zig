import AtgCheck.ZigDenseShadow
import AtgCheck.ZigTensorFinish

/-! A tensor may be built while earlier temporary arrays are still
live. At each stage the frame is relative to the current state of
those arrays. A release removes exactly the top scratch block. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}
variable {ds cs es : List ℕ} {x y : K} {g : Heap K}
variable {rep : K → R → Prop} {X Y Z : ℕ → R} {allow : Stop → Prop} {P : Heap K → Tensor → Prop}
variable {vs : List Span} {o : Outcome K Tensor} {err : Stop}

namespace Ready

theorem pop (a : Ready p h g owner ds d) (hv : v.id < h.next) :
    Ready p (h.retire v) (g.retire v) owner ds d := by
  have l := (hv.trans_le a.left).ne'
  have r := (hv.trans_le a.right).ne'
  exact ⟨⟨a.valid.shape,a.valid.dims.retire l,Heap.valid_other a.valid.live r,a.valid.len⟩,
    a.allocated,a.dims.retire l,a.data.retire r,a.left,a.right,a.frame.retire_both v⟩

theorem put_word (a : Ready p h g owner ds d) (hv : v.id < h.next) (i t : ℕ) :
    Ready p (h.putWord v i t) (g.putWord v i t) owner ds d :=
  ⟨⟨a.valid.shape,a.valid.dims.other (hv.trans_le a.left).ne' i t,a.valid.live,a.valid.len⟩,
    a.allocated,a.dims,a.data,a.left,a.right,a.frame.put_both v i t⟩

theorem overwrite_words (a : Ready p h g owner ds d) (hv : v.id < h.next)
    (fnc : ℕ → Option ℕ) :
    Ready p (h.overwriteWords v fnc) (g.overwriteWords v fnc) owner ds d :=
  ⟨⟨a.valid.shape,a.valid.dims.overwrite_other (hv.trans_le a.left).ne' fnc,
    a.valid.live,a.valid.len⟩,
    a.allocated,a.dims,a.data,a.left,a.right,a.frame.overwrite_both v fnc⟩

end Ready

def Scoped (p : ℕ) (h : Heap K) (owner : ℕ) (vs : List Span) (ds : List ℕ)
    (allow : Stop → Prop) (rep : K → R → Prop) (X : ℕ → R) (y : Outcome K Tensor) : Prop :=
  ∃ t, h.Scratch t owner vs ∧ Clean t allow (ResultOf p t owner ds (Elements rep X)) y

namespace Scoped

theorem failed (pool : h.Scratch g owner vs) (he : allow err) :
    Scoped p h owner vs ds allow rep X (g,.error err) :=
  ⟨g,pool,he,Heap.Restored.refl g⟩

theorem safe (a : Scoped p h owner vs ds allow rep X o) (errors : CheckedErrors allow) :
    Control.safe o.2 := by
  obtain ⟨_,_,cert⟩ := a
  cases e : o.2 with
  | ok => trivial
  | error err =>
    obtain ⟨_,rfl⟩ := errors err (cert.failure e).1
    trivial

theorem finish (a : Scoped p h owner [] ds allow rep X o) :
    Clean h allow (ResultOf p h owner ds (Elements rep X)) o := by
  obtain ⟨_,pool,cert⟩ := a
  unfold Clean
  cases e : o.2 with
  | ok d =>
    obtain ⟨ready,entries⟩ := cert.success e
    exact ⟨ready.pre pool.finish,entries⟩
  | error err =>
    obtain ⟨allowed,restored⟩ := cert.failure e
    exact ⟨allowed,pool.finish.trans restored⟩

theorem pop (a : Scoped p h owner (v::vs) ds allow rep X o) :
    Scoped p h owner vs ds allow rep X
      (Outcome.after false (fun g => g.free owner .index v) o) := by
  obtain ⟨g,pool,cert⟩ := a
  refine ⟨g.retire v,pool.pop,?_⟩
  have hv := pool.head
  cases o with
  | mk t y =>
    cases y with
    | ok d =>
      obtain ⟨ready,cells⟩ := cert.success rfl
      change Clean _ _ _ ((t.free owner .index v).seq _)
      rw [(ready.keeps.owns hv.1 hv).free,Outcome.seq_ok]
      refine ⟨ready.pop hv.1,?_⟩
      intro i hi
      exact (cells i hi).move (Heap.load_retire ready.valid.live (hv.1.trans_le ready.right).ne' i)
    | error err =>
      obtain ⟨allowed,restored⟩ := cert.failure rfl
      change Clean _ _ _ ((t.free owner .index v).seq _)
      rw [(restored.keeps.owns hv.1 hv).free,Outcome.seq_ok]
      exact ⟨allowed,restored.retire_both v⟩

theorem cleanup {code : Code .tensor Γ} (a : Slot Γ .allocator) (b : Slot Γ .words)
    (ha : a.name ∉ code.targets) (hb : b.name ∉ code.targets)
    (ax : a.get s = owner) (bx : b.get s = v) (errors : CheckedErrors allow)
    (q : Scoped p h owner (v::vs) ds allow rep X (code.run p fuel f s g)) :
    Scoped p h owner vs ds allow rep X
      ((Code.cleanup false (.freeWords (.read a) (.read b)) code).run p fuel f s g) := by
  rw [Code.run_free_words _ _ _ _ ha hb (q.safe errors),ax,bx]
  exact q.pop

end Scoped
end Ten
end AtgCheck.Zig.Dense
