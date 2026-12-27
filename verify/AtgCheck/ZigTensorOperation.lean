import AtgCheck.ZigTensorScratch

/-! Multi-allocation result contract. An output-size overflow is
kept separate from a scalar overflow. OutOfMemory requires that
the allocator can actually refuse storage. If the output fits,
the allocator always supplies storage and the scalar operations
are total, then the operation must succeed. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}
variable {ds cs es : List ℕ} {x y : K} {g : Heap K}
variable {rep : K → R → Prop} {X Y Z : ℕ → R} {allow : Stop → Prop} {P : Heap K → Tensor → Prop}
variable {vs : List Span} {o : Outcome K Tensor} {err : Stop}

def Fail (p : ℕ) (h : Heap K) (owner : ℕ) (ds : List ℕ)
    (allow : Stop → Prop) (e : Stop) : Prop :=
  (e = .err .outOfMemory ∧ ¬ h.Supplied owner) ∨
  (e = .err .overflow ∧ ¬ Fits p ds.prod) ∨
  (e = .err .invalidDimension ∧ ds.prod = 0) ∨ (Shape p ds ∧ allow e)

theorem Fail.checked (p : ℕ) (h : Heap K) (owner : ℕ) (ds : List ℕ)
    (errors : CheckedErrors allow) : CheckedErrors (Fail p h owner ds allow) := by
  rintro _ (⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨_,he⟩)
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩
  exact errors _ he

theorem Fail.oom {k : Medium} (keep : Heap.Keeps h.next h g)
    (reject : ¬ g.accepts owner k n = true) :
    Fail p h owner ds allow (.err .outOfMemory) :=
  Or.inl ⟨rfl,fun a => reject ((a.forward keep).accepts k n)⟩

theorem Fail.size (bad : ¬ Fits p ds.prod) : Fail p h owner ds allow (.err .overflow) :=
  Or.inr (Or.inl ⟨rfl,bad⟩)

theorem Fail.zero (bad : ds.prod = 0) : Fail p h owner ds allow (.err .invalidDimension) :=
  Or.inr (Or.inr (Or.inl ⟨rfl,bad⟩))

theorem Fail.scalar (a : Shape p ds) (he : allow err) : Fail p h owner ds allow err :=
  Or.inr (Or.inr (Or.inr ⟨a,he⟩))

def Operation (p : ℕ) (h : Heap K) (owner : ℕ) (ds : List ℕ) (allow : Stop → Prop)
    (rep : K → R → Prop) (X : ℕ → R) (y : Outcome K Tensor) : Prop :=
  Clean h (Fail p h owner ds allow) (ResultOf p h owner ds (Elements rep X)) y

namespace Operation

theorem success (a : Operation p h owner ds allow rep X o) (ok : o.2 = .ok out) :
    Ready p h o.1 owner ds out ∧ out.Model p rep o.1 ds X := by
  obtain ⟨ready,cells⟩ := Clean.success a ok
  exact ⟨ready,ready.valid,cells⟩

theorem failure (a : Operation p h owner ds allow rep X o) (bad : o.2 = .error err) :
    Fail p h owner ds allow err ∧ h.Restored o.1 := Clean.failure a bad

theorem total (a : Operation p h owner ds Family.Never rep X o)
    (hd : Shape p ds) (supply : h.Supplied owner) :
    ∃ out, o.2 = .ok out ∧ Ready p h o.1 owner ds out ∧ out.Model p rep o.1 ds X := by
  cases he : o.2 with
  | ok out => exact ⟨out,rfl,a.success he⟩
  | error =>
    exfalso
    rcases (a.failure he).1 with h|h|h|h
    · exact h.2 supply
    · exact h.2 hd.size
    · exact hd.positive.ne' h.2
    exact h.2

theorem congr (a : Operation p h owner ds allow rep X o) (e : ∀ i < ds.prod, Y i = X i) :
    Operation p h owner ds allow rep Y o := by
  apply Clean.map a (fun _ h => h)
  intro g d h
  exact ⟨h.1,Tensor.Entries.congr h.2 (fun i hi => e i (hi.trans_eq h.1.valid.len))⟩

end Operation

theorem permits (a : h.Supplied owner) (ds : List ℕ) : permitted h owner ds = true :=
  Bool.and_eq_true _ _ |>.mpr ⟨a.accepts _ _,
    (a.forward (Heap.reserve_keeps h owner .index ds.length)).accepts _ _⟩

theorem Scoped.produced (pool : h.Scratch g owner vs) (shape : Shape p ds)
    (q : Produces p g owner ds allow (Elements rep X) o) :
    Scoped p h owner vs ds (Fail p h owner ds allow) rep X o := by
  refine ⟨g,pool,?_⟩
  unfold Produces at q
  split at q
  · exact q.map (fun _ => Fail.scalar shape) (fun _ _ h => h)
  rename_i reject
  unfold Clean
  rw [q.1]
  exact ⟨Or.inl ⟨rfl,fun a => reject (permits (a.forward pool.keeps) ds)⟩,q.2⟩

theorem Scoped.allocated (pool : h.Scratch g owner vs) (n : ℕ)
    (body : Span → Effect K Tensor)
    (run : ∀ w t, g.Fresh t owner .index w → w.len = n →
      Scoped p h owner vs ds (Fail p h owner ds allow) rep X (body w t)) :
    Scoped p h owner vs ds (Fail p h owner ds allow) rep X
      ((g.alloc owner .index n).seq body) := by
  rw [Heap.alloc]
  split
  · exact run _ _ (Heap.Fresh.reserve ..) rfl
  rename_i reject
  exact Scoped.failed pool (Fail.oom pool.keeps reject)

end Ten
end AtgCheck.Zig.Dense
