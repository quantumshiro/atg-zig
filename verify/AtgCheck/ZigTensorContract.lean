import AtgCheck.ZigTensorConstruction

/-! Creation and use of a fresh tensor result. The checked size
guarantee precedes the two independent allocator decisions. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}
variable {ds cs es : List ℕ} {x y : K} {g : Heap K}
variable {rep : K → R → Prop} {X Y Z : ℕ → R} {allow : Stop → Prop} {P : Heap K → Tensor → Prop}

def permitted (h : Heap K) (owner : ℕ) (ds : List ℕ) :=
  h.accepts owner .index ds.length &&
    (h.reserve owner .index ds.length).accepts owner .element ds.prod

def ResultOf (p : ℕ) (h : Heap K) (owner : ℕ) (ds : List ℕ)
    (P : Heap K → Tensor → Prop) (g : Heap K) (d : Tensor) : Prop :=
  Ready p h g owner ds d ∧ P g d

def Produces (p : ℕ) (h : Heap K) (a : ℕ) (ds : List ℕ) (allow : Stop → Prop)
    (P : Heap K → Tensor → Prop) (y : Outcome K Tensor) : Prop :=
  if permitted h a ds then Clean h allow (ResultOf p h a ds P) y
  else y.2 = .error (.err .outOfMemory) ∧ h.Restored y.1

def Elements (rep : K → R → Prop) (X : ℕ → R) (g : Heap K) (d : Tensor) :=
  Tensor.Entries rep g d X

def Stopped (p : ℕ) (h : Heap K) (owner : ℕ) (ds : List ℕ) (d : Tensor)
    (allow : Stop → Prop) (g : Heap K) (e : Stop) : Prop :=
  Ready p h g owner ds d ∧ allow e ∧ ∃ fault, e = .err fault

namespace Produces
variable {y : Outcome K Tensor}

theorem success (q : Produces p h owner ds allow P y) (ho : y.2 = .ok d) :
    Ready p h y.1 owner ds d ∧ P y.1 d := by
  unfold Produces at q
  split at q
  · exact q.success ho
  rw [q.1] at ho
  contradiction

theorem complete (q : Produces p h owner ds Family.Never P y)
    (grant : permitted h owner ds = true) :
    ∃ d, y.2 = .ok d ∧ Ready p h y.1 owner ds d ∧ P y.1 d := by
  rw [Produces,if_pos grant] at q
  exact q.total

theorem map {P' : Heap K → Tensor → Prop} (q : Produces p h owner ds allow P y)
    (imp : ∀ g out, Ready p h g owner ds out → P g out → P' g out) :
    Produces p h owner ds allow P' y := by
  unfold Produces at q ⊢
  split_ifs at q ⊢
  · exact q.map (fun _ he => he) (fun _ _ h => ⟨h.1,imp _ _ h.1 h.2⟩)
  exact q

theorem failure (q : Produces p h owner ds allow P y) {e : Stop} (ho : y.2 = .error e) :
    ((e = .err .outOfMemory ∧ permitted h owner ds = false) ∨ allow e) ∧ h.Restored y.1 := by
  unfold Produces at q
  split at q
  · exact ⟨Or.inr (q.failure ho).1,(q.failure ho).2⟩
  rename_i hn
  rw [q.1] at ho
  cases ho
  exact ⟨Or.inl ⟨rfl,Bool.eq_false_iff.mpr hn⟩,q.2⟩

end Produces

theorem prepared (hd : Shape p ds) (hf : h.Fresh g owner .index v)
    (hv : g.Words v ds) (x : K) :
    Ready p h (filled g owner ds.prod x) owner ds (blank g owner v ds.prod) ∧
      Tensor.Entries Eq (filled g owner ds.prod x) (blank g owner v ds.prod) (fun _ => x) := by
  have a := (Heap.Fresh.reserve g owner .element ds.prod).overwrite (fun _ => some x)
  refine ⟨⟨⟨hd,hv.advance a.keeps,a.owns.valid,rfl⟩,rfl,a.keeps.owns hf.owns.1 hf.owns,
    a.owns,hf.id.ge,hf.keeps.next,hf.returns.seq a.returns⟩,?_⟩
  intro i hi
  exact Cell.eq_iff.mpr (Heap.load_fill (Heap.fresh_owns g owner .element ds.prod).valid hi x)

theorem launch (owner : ℕ) (hd : Shape p ds) (hv : h.Words v ds) (x : K)
    (body : Tensor → Effect K Tensor)
    (run : ∀ d g, Ready p h g owner ds d → Tensor.Entries Eq g d (fun _ => x) →
      Clean h allow (ResultOf p h owner ds P) (body d g)) :
    Produces p h owner ds allow P
      (Outcome.seq (initialized h owner v ds.prod x) body) := by
  have hp := Heap.duplicate_fresh h owner v
  have he : permitted h owner ds =
      (h.accepts owner .index v.len &&
        (h.duplicated owner v).accepts owner .element ds.prod) := by
    unfold permitted
    rw [← hv.len]
    rfl
  rw [Produces,he,initialized]
  by_cases shape : h.accepts owner .index v.len = true
  · rw [if_pos shape,shape,Bool.true_and,build]
    split
    · exact run _ _ (prepared hd hp (hv.duplicate owner) x).1 (prepared hd hp (hv.duplicate owner) x).2
    exact ⟨rfl,hp.retire⟩
  rw [if_neg shape,Bool.eq_false_iff.mpr shape]
  exact ⟨rfl,Heap.Restored.refl h⟩

end Ten
end AtgCheck.Zig.Dense
