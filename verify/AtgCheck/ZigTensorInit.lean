import AtgCheck.ZigTensorContract

/-! The constructor handles every list of dimensions. Its size
errors precede any allocation. The empty format requests one
element. A shape of positive volume fitting a machine word can
fail only if one of the allocations is refused. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}
variable {ds cs es : List ℕ} {x y : K} {g : Heap K}
variable {rep : K → R → Prop} {X Y Z : ℕ → R} {allow : Stop → Prop} {P : Heap K → Tensor → Prop}

theorem shape_iff (hp : 0 < p) (hl : Fits p ds.length) :
    Size.product p 1 ds = .ok n ↔ n = ds.prod ∧ Shape p ds := by
  have hw : Fits p 1 := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hp.ne'
  rw [Size.success Nat.one_pos hw,one_mul]
  constructor
  · rintro ⟨rfl,pos,size⟩
    exact ⟨rfl,hl,size,pos⟩
  rintro ⟨rfl,a⟩
  exact ⟨rfl,a.positive,a.size⟩

theorem planned (a : Shape p ds) : Size.product p 1 ds = .ok ds.prod :=
  (shape_iff a.width a.length).mpr ⟨rfl,a⟩

theorem init_valid (fuel : ℕ) (f : Links K) (owner : ℕ)
    (hd : Shape p ds) (hv : h.Words v ds) :
    init.run p fuel (layout p fuel f) (owner,v,()) h =
      initialized h owner v ds.prod f.ops.zero := by
  rw [init_run fuel f owner hd.width hv,planned hd,invoke_ok]

theorem launched (owner : ℕ) (hd : Shape p ds) (hv : h.Words v ds) (x : K) :
    Produces p h owner ds Family.Never (Elements Eq (fun _ => x))
      (initialized h owner v ds.prod x) := by
  let pass : Tensor → Effect K Tensor := fun d g => (g,.ok d)
  have back : ∀ y : Outcome K Tensor, y.seq pass = y := by
    rintro ⟨_,_|_⟩ <;> rfl
  rw [← back (initialized h owner v ds.prod x)]
  apply launch owner hd hv
  exact fun _ _ a c => ⟨a,c⟩

def InitCorrect (proc : Method Build .tensor) : Prop :=
  ∀ {K : Type} p fuel (f : Links K) (h : Heap K) (owner : ℕ) (v : Span) (ds : List ℕ),
    0 < p → Fits p ds.length → h.Words v ds →
    let y := proc.run p fuel (layout p fuel f) (owner,v,()) h
    y = invoke h (Size.product p 1 ds) (fun n g => initialized g owner v n f.ops.zero) ∧
    (Shape p ds → Produces p h owner ds Family.Never (Elements Eq (fun _ => f.ops.zero)) y) ∧
    ((∃ d, y.2 = .ok d) ↔ Shape p ds ∧ permitted h owner ds) ∧
    (∀ e, y.2 = .error e →
      h.Restored y.1 ∧ (Size.product p 1 ds = .error e ∨ e = .err .outOfMemory))

theorem init_correct : InitCorrect init := by
  intro K p fuel f h owner v ds hp hl hv y
  have eq : y = _ := init_run fuel f owner hp hv
  refine ⟨eq,?_,?_,?_⟩
  · intro hd
    rw [eq,planned hd,invoke_ok]
    exact launched owner hd hv _
  · rw [eq]
    cases ho : Size.product p 1 ds with
    | error err =>
      constructor
      · rintro ⟨d,e⟩
        cases e
      intro e
      rw [planned e.1] at ho
      contradiction
    | ok n =>
      obtain ⟨rfl,hd⟩ := (shape_iff hp hl).mp ho
      rw [invoke_ok]
      have launch := launched owner hd hv f.ops.zero
      constructor
      · rintro ⟨d,ok⟩
        refine ⟨hd,?_⟩
        by_contra bad
        rw [Produces,if_neg bad] at launch
        rw [launch.1] at ok
        contradiction
      intro grant
      obtain ⟨d,e,_⟩ := launch.complete grant.2
      exact ⟨d,e⟩
  intro e err
  rw [eq] at err ⊢
  cases ho : Size.product p 1 ds with
  | error err' =>
    rw [ho,invoke_error] at err
    cases err
    exact ⟨Heap.Restored.refl _,Or.inl rfl⟩
  | ok n =>
    rw [ho,invoke_ok] at err
    obtain ⟨rfl,hd⟩ := (shape_iff hp hl).mp ho
    obtain ⟨no,k⟩ := (launched owner hd hv f.ops.zero).failure err
    exact ⟨k,Or.inr ((no.resolve_right id).1)⟩

end Ten
end AtgCheck.Zig.Dense
