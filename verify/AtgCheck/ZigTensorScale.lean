import AtgCheck.ZigTensorFinish

/-! Exact pointwise right multiplication. The allocator may fail
at either request. Every later arithmetic failure triggers deinit. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}
variable {ds cs es : List ℕ} {x y : K} {g : Heap K}
variable {rep : K → R → Prop} {X Y Z : ℕ → R} {allow : Stop → Prop} {P : Heap K → Tensor → Prop}
variable [Ring R]

def scaled (X : ℕ → R) (a : R) (i : ℕ) := X i * a

def scaleTrack (K : Type) (d out : Tensor) (n : ℕ) : Track K (Address × K) :=
  (Track.addresses out.data).pair (Track.values d.data) (some n)

theorem scale_track (p : ℕ) (f : Links K) (g : Heap K) (d out : Tensor) (owner : ℕ) (x : K)
    (hd : d.data.len = n) (ho : out.data.len = n) :
    (Source.addresses (.unary .tData d₀) : Source Scaled .address).zip p g f (out,d,owner,x,())
      (.values (.unary .tData d₁)) = .ok (scaleTrack K d out n) := by
  simp only [Source.zip,Source.eval,Term.eval,Slot.get,Unary.eval,ok_bind,pure,Except.pure]
  exact Track.zip_eq (congrArg some ho) (congrArg some hd)

theorem scale_step {a : R} (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (errors : CheckedErrors allow) (hd : d.Model p rep h ds X)
    (hx : rep x a) (hi : i < ds.prod) (inv : Built p h owner ds out rep (scaled X a) i g) :
    ∃ ptr y, (scaleTrack K d out ds.prod).fetch i g = .ok (ptr,y) ∧
      Stable true (ptr,y,out,d,owner,x,()) (Built p h owner ds out rep (scaled X a) (i+1))
        (Stopped p h owner ds out allow)
        (scaleStore.exec p fuel (links p fuel f) ((ptr,y,out,d,owner,x,()),g)) := by
  obtain ⟨y,hy,ry⟩ := (hd.transfer inv.1.keeps).flat hi
  refine ⟨⟨out.data,i⟩,y,?_,?_⟩
  · unfold scaleTrack
    exact Track.pair_fetch rfl hy _
  unfold scaleStore
  apply inv.write (Γ := ("y",.address)::("x",.item)::Scaled) hi errors fuel
  · rfl
  exact law.mul ry hx

def scaleWork : Code .tensor Scaled := .cleanup true (.tDeinit d₀) scaleLoop

theorem scale_work {a : R} (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (errors : CheckedErrors allow) (hd : d.Model p rep h ds X)
    (hx : rep x a) (ready : Ready p h g owner ds out) :
    Clean h allow (ResultOf p h owner ds (Elements rep (scaled X a)))
      (scaleWork.run p fuel (links p fuel f) (out,d,owner,x,()) g) := by
  have track := scale_track p (links p fuel f) g d out owner x hd.valid.len ready.valid.len
  have start : Built p h owner ds out rep (scaled X a) 0 g := ⟨ready,Prefix.empty _ _ _ _⟩
  have run := Stable.two (fuel := fuel) (Built p h owner ds out rep (scaled X a))
    (Stopped p h owner ds out allow) _ _ scaleStore track (m := ds.prod) rfl start
    (fun _ hi _ inv => scale_step fuel law errors hd hx hi inv)
  rw [scaleWork,Code.run,Code.exec,scaleLoop,Code.exec]
  apply cleanup
  exact run.map (fun _ h => ⟨h.1,h.2.result⟩) (fun _ _ h => h)

def ScaleCorrect (proc : Method Scale .tensor) : Prop :=
  ∀ {K R : Type} [Ring R] p fuel (f : Links K) (h : Heap K) d ds owner x (a : R)
    (allow : Stop → Prop) (rep : K → R → Prop) (X : ℕ → R),
    Family.ExactOps p allow rep f.ops → CheckedErrors allow →
    Tensor.Model p rep h d ds X → rep x a →
    Produces p h owner ds allow (Elements rep (scaled X a))
      (proc.run p fuel (links p fuel f) (d,owner,x,()) h)

theorem scale_correct : ScaleCorrect scale := by
  intro K R inst p fuel f h d ds owner x a allow rep X law errors hd hx
  have src : scale.body = Code.bind "out" true (.tInit d₁ (.unary .dims d₀)) scaleWork := rfl
  rw [Method.run,src,Code.run_bind]
  change Produces _ _ _ _ _ _ (((links p fuel f).tInit owner d.dims h).seq _)
  rw [allocate fuel f owner hd.valid.shape hd.valid.dims]
  apply launch owner hd.valid.shape hd.valid.dims
  exact fun _ _ ready _ => scale_work fuel law errors hd hx ready

end Ten
end AtgCheck.Zig.Dense
