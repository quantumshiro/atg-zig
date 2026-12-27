import AtgCheck.ZigTensorDimensions

/-! The zipped dimension loop writes one length per input site.
A failed checked operation leaves all temporaries owned and all
preexisting allocations unchanged. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}
variable {ds cs es : List ℕ} {x y : K} {g : Heap K}
variable {rep : K → R → Prop} {X Y Z : ℕ → R} {allow : Stop → Prop} {P : Heap K → Tensor → Prop}
variable {vs : List Span} {o : Outcome K Tensor} {err : Stop}
variable {op : Checked}

theorem dimension_step (fuel : ℕ) (f : Links K) (op : Checked) (s : Stack K Γ)
    (hd : d.Valid p h ds) (he : e.Valid p h es)
    (same : ds.length = es.length) (mem : v ∈ vs) (len : v.len = ds.length)
    (hi : i < ds.length) (a : Formed h owner vs v (joined op ds es) i g) :
    ∃ ptr x y, (dimensionTrack K v d.dims e.dims ds.length).fetch i g = .ok (ptr,x,y) ∧
    Stable true (ptr,x,y,s)
      (Formed h owner vs v (joined op ds es) (i+1))
      (Oversize p h owner vs (joined op ds es))
      ((makeDimension op Γ).exec p fuel f ((ptr,x,y,s),g)) := by
  refine ⟨⟨v,i⟩,ds[i],es[i]'(hi.trans_eq same),?_,?_⟩
  · unfold dimensionTrack
    apply Track.pair_fetch rfl
    exact Track.pair_fetch ((hd.dims.advance a.1.keeps).loadWord hi)
      ((he.dims.advance a.1.keeps).loadWord (hi.trans_eq same)) _
  have lt := hi.trans_eq (joined_len op same).symm
  rw [dimension_store]
  by_cases fit : Fits p (localSize op ds[i] (es[i]'(hi.trans_eq same)))
  · rw [← joined_get op same hi] at fit ⊢
    have good : check p .ptr (joined op ds es)[i] (.err .overflow) =
        .ok (joined op ds es)[i] := if_pos fit
    rw [good,Run.expect_ok,Heap.storeWord_eq (a.1.owns v mem).valid
      (hi.trans_eq len.symm),Control.accept_ok]
    exact Stable.next ⟨a.1.put mem _ _,a.2.next lt⟩
  have bad : check p .ptr (localSize op ds[i] (es[i]'(hi.trans_eq same))) (.err .overflow) =
      .error (.err .overflow) := if_neg fit
  rw [bad,Run.expect_error]
  exact Stable.halt ⟨a.1,rfl,joined_failure same
    (joined_positive op hd.shape.positive he.shape.positive same) hi fit⟩

theorem dimension_track (p : ℕ) (f : Links K)
    {x : Term Γ .words} {y z : Term Γ .indices}
    (hv : x.eval p g f s = .ok v) (hd : y.eval p g f s = .ok d.dims)
    (he : z.eval p g f s = .ok e.dims)
    (lv : v.len = n) (ld : d.dims.len = n) (le : e.dims.len = n) :
    (Source.positions x).triple p g f s (.indices y) (.indices z) =
      .ok (dimensionTrack K v d.dims e.dims n) := by
  have pair := Track.zip_eq (t := Track.indices (K := K) d.dims) (u := Track.indices e.dims)
    (n := n) (congrArg some ld) (congrArg some le)
  simp only [Source.triple,Source.zip,Source.eval,hv,hd,he,ok_bind,pure,Except.pure,pair]
  exact Track.zip_eq (congrArg some lv) rfl

theorem dimensions (fuel : ℕ) (f : Links K) (op : Checked) (s : Stack K Γ)
    (hd : d.Valid p h ds) (he : e.Valid p h es) (pool : h.Scratch g owner vs)
    (same : ds.length = es.length) (mem : v ∈ vs) (len : v.len = ds.length)
    (x : Term Γ .words) (y z : Term Γ .indices)
    (vx : x.eval p g f s = .ok v) (vy : y.eval p g f s = .ok d.dims)
    (vz : z.eval p g f s = .ok e.dims)
    (body : Code .tensor Γ)
    (run : ∀ t, h.Scratch t owner vs → t.Words v (joined op ds es) →
      Scoped p h owner vs (joined op ds es) (Fail p h owner (joined op ds es) allow)
        rep X (body.run p fuel f s t)) :
    Scoped p h owner vs (joined op ds es) (Fail p h owner (joined op ds es) allow) rep X
      ((Code.triple false "d" "x" "y" (.positions x) (.indices y) (.indices z)
        (makeDimension op Γ) body).run p fuel f s g) := by
  have track := dimension_track p f vx vy vz len hd.dims.len (he.dims.len.trans same.symm)
  have initial : Formed h owner vs v (joined op ds es) 0 g :=
    ⟨pool,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  have loop := Stable.three (fuel := fuel) (Formed h owner vs v (joined op ds es))
    (Oversize p h owner vs (joined op ds es)) _ _ _ (makeDimension op Γ)
    track (m := ds.length) rfl initial
    (fun _ hi _ a => dimension_step fuel f op s hd he same mem len hi a)
  rw [Code.run,Code.exec]
  generalize Track.loop _ _ _ = result at loop ⊢
  cases loop with
  | again e _ => contradiction
  | @next q a =>
    rcases q with ⟨u,t⟩
    obtain ⟨(rfl : u = s),fresh,cells⟩ := a
    rw [Run.bind_next]
    have eq := joined_len op same
    exact run t fresh ⟨(fresh.owns _ mem).valid,len.trans eq.symm,
      fun i hi => cells i (hi.trans_eq eq) hi⟩
  | @halt q e a =>
    obtain ⟨-,fresh,rfl,bad⟩ := a
    exact Scoped.failed fresh (Fail.size bad)

end Ten
end AtgCheck.Zig.Dense
