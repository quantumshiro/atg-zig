import AtgCheck.ZigTensorAccess

/-! Tensor shape and value equality. Different dimensions are
detected before accessing either entry array. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}
variable {ds cs es : List ℕ} {x y : K} {g : Heap K}
variable {rep : K → R → Prop} {X Y Z : ℕ → R} {allow : Stop → Prop} {P : Heap K → Tensor → Prop}

def SameShapeCorrect (proc : Method Pair .boolean) : Prop :=
  ∀ {K : Type} p fuel (f : Links K) (h : Heap K) (d e : Tensor) ds es,
    h.Words d.dims ds → h.Words e.dims es →
    proc.run p fuel f (d,e,()) h = (h,.ok (decide (ds = es)))

theorem sameShape_correct : SameShapeCorrect sameShape := by
  intro K p fuel f h d e ds es hd he
  rw [sameShape,Method.run,Code.run_ret]
  change (h,Binary.same.eval p h f d.dims e.dims) = _
  rw [Binary.eval,hd.indices,ok_bind,he.indices,ok_bind]
  rfl

def links (p fuel : ℕ) (f : Links K) : Links K :=
  { f with
    size := fun ds => (Kernels.size.run p fuel {} (ds,())).2
    encode := fun ds cs => (Kernels.encode.run p fuel {} (ds,cs,())).2
    tInit := fun a dims => init.run p fuel (layout p fuel f) (a,dims,())
    tDeinit := fun d => deinit.run p fuel f (some d,())
    tFromSlice := fun owner dims data =>
      fromSlice.run p fuel (withInit p fuel f) (owner,dims,data,())
    sameShape := fun h d e => (sameShape.run p fuel f (d,e,()) h).2
    tSet := fun d v x => set.run p fuel (layout p fuel f) (d,v,x,())
    tClone := fun d a => clone.run p fuel (withCopy p fuel f) (d,a,()) }

theorem ops (p fuel : ℕ) (f : Links K) : (links p fuel f).ops = f.ops := rfl

theorem allocate (fuel : ℕ) (f : Links K) (owner : ℕ)
    (hd : Shape p ds) (hv : h.Words v ds) :
    (links p fuel f).tInit owner v h = initialized h owner v ds.prod f.ops.zero :=
  init_valid fuel f owner hd hv

theorem release (fuel : ℕ) (f : Links K) (a : Ready p h g owner ds d) :
    (links p fuel f).tDeinit d g = (freed g d,.ok ()) := a.deinit fuel f

theorem store (fuel : ℕ) (f : Links K) (hd : d.Valid p h ds) (hv : h.Words v cs)
    (hi : Digits ds cs) (x : K) :
    (links p fuel f).tSet d v x h = (h.put d.data (position ds cs) x,.ok ()) :=
  write fuel f hd hv hi x

theorem same (p fuel : ℕ) (f : Links K) (hd : h.Words d.dims ds) (he : h.Words e.dims es) :
    (links p fuel f).sameShape h d e = .ok (decide (ds = es)) :=
  congrArg Prod.snd (sameShape_correct p fuel f h d e ds es hd he)

theorem different (fuel : ℕ) (f : Links K) (hd : d.Valid p h ds) (he : e.Valid p h es)
    {x y : Term Γ .tensor} (hx : x.eval p h (links p fuel f) s = .ok d)
    (hy : y.eval p h (links p fuel f) s = .ok e) :
    (Term.unary .not (.binary .sameShape x y)).eval p h (links p fuel f) s =
      .ok (decide (ds ≠ es)) := by
  rw [Term.eval,Term.binary_ok _ hx hy,Binary.eval,same p fuel f hd.dims he.dims,ok_bind]
  simp only [Unary.eval,ne_eq,decide_not]

def Same (ds es : List ℕ) (X Y : ℕ → R) :=
  ds = es ∧ ∀ i < ds.prod, X i = Y i

def EqlCorrect (proc : Method Pair .boolean) : Prop :=
  ∀ {K R : Type} [Ring R] p fuel (f : Links K) (h : Heap K) d e ds es
    (allow : Stop → Prop) (rep : K → R → Prop) (X Y : ℕ → R),
    Family.ExactOps p allow rep f.ops → Tensor.Model p rep h d ds X → Tensor.Model p rep h e es Y →
    ∃ b : Bool, proc.run p fuel (links p fuel f) (d,e,()) h = (h,.ok b) ∧ (b = true ↔ Same ds es X Y)

theorem eql_body : eql.body =
    Code.guard false (.unary .not (.binary .sameShape d₀ d₁)) (.ret (.bool false))
      (Equality.compare (.unary .tData d₀) (.unary .tData d₁)) := rfl

theorem eql_correct : EqlCorrect eql := by
  intro K R inst p fuel f h d e ds es allow rep X Y law hd he
  have ne : (Term.unary .not (.binary .sameShape d₀ d₁) : Term Pair _).eval p h
      (links p fuel f) (d,e,()) = .ok (decide (ds ≠ es)) :=
    different fuel f hd.valid he.valid rfl rfl
  rw [Method.run,eql_body,Code.run_guard_return,ne,invoke_ok]
  by_cases hm : ds ≠ es
  · rw [if_pos (decide_eq_true hm)]
    exact ⟨false,rfl,iff_of_false (by decide) (fun h => hm h.1)⟩
  simp only [decide_eq_true_eq,if_neg hm]
  obtain rfl := not_not.mp hm
  have len := hd.valid.len.trans he.valid.len.symm
  have hv : (Term.unary .tData d₀ : Term Pair _).eval p h (links p fuel f) (d,e,()) = .ok d.data := rfl
  have hw : (Term.unary .tData d₁ : Term Pair _).eval p h (links p fuel f) (d,e,()) = .ok e.data := rfl
  obtain ⟨b,hb,eq⟩ := Equality.compare_run (f := links p fuel f) (X := X) (Y := Y)
    law fuel hv hw len hd.entries he.entries
  exact ⟨b,hb,by simpa only [Same,hd.valid.len,true_and] using eq⟩

end Ten
end AtgCheck.Zig.Dense
