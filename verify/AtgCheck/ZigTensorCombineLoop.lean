import AtgCheck.ZigTensorScale

/-! One synchronized write traversal implements both choices of
the private combine method. Only the selected branch may fail. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}
variable {ds cs es : List ℕ} {x y : K} {g : Heap K}
variable {rep : K → R → Prop} {X Y Z : ℕ → R} {allow : Stop → Prop} {P : Heap K → Tensor → Prop}
variable [Ring R]

def combined (minus : Bool) (X Y : ℕ → R) (i : ℕ) :=
  if minus then X i - Y i else X i + Y i

def combineTrack (K : Type) (d e out : Tensor) (n : ℕ) : Track K (Address × K × K) :=
  (Track.addresses out.data).pair ((Track.values d.data).pair (Track.values e.data) (some n))
    (some n)

theorem combine_track (p : ℕ) (f : Links K) (g : Heap K) (d e out : Tensor) (owner : ℕ)
    (minus : Bool) (hd : d.data.len = n) (he : e.data.len = n) (ho : out.data.len = n) :
    (Source.addresses (.unary .tData d₀) : Source Combined .address).triple p g f
      (out,d,owner,e,minus,()) (.values (.unary .tData d₁)) (.values (.unary .tData d₃)) =
        .ok (combineTrack K d e out n) := by
  have pair := Track.zip_eq (t := Track.values (K := K) d.data) (u := Track.values e.data)
    (n := n) (congrArg some hd) (congrArg some he)
  simp only [Source.triple,Source.zip,Source.eval,Term.eval,Slot.get,Unary.eval,ok_bind,
    pure,Except.pure,pair]
  exact Track.zip_eq (congrArg some ho) rfl

theorem combine_step (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (errors : CheckedErrors allow) (hd : d.Model p rep h ds X) (he : e.Model p rep h ds Y)
    (minus : Bool) (hi : i < ds.prod) (inv : Built p h owner ds out rep (combined minus X Y) i g) :
    ∃ ptr x y, (combineTrack K d e out ds.prod).fetch i g = .ok (ptr,x,y) ∧
      Stable true (ptr,x,y,out,d,owner,e,minus,())
        (Built p h owner ds out rep (combined minus X Y) (i+1))
        (Stopped p h owner ds out allow)
        (combineStore.exec p fuel (links p fuel f) ((ptr,x,y,out,d,owner,e,minus,()),g)) := by
  obtain ⟨x,hx,rx⟩ := (hd.transfer inv.1.keeps).flat hi
  obtain ⟨y,hy,ry⟩ := (he.transfer inv.1.keeps).flat hi
  refine ⟨⟨out.data,i⟩,x,y,?_,?_⟩
  · unfold combineTrack
    apply Track.pair_fetch rfl
    exact Track.pair_fetch hx hy _
  unfold combineStore
  apply inv.write (Γ := ("z",.address)::("x",.item)::("y",.item)::Combined) hi errors fuel
  · rfl
  cases minus with
  | false => exact law.add rx ry
  | true => exact law.sub rx ry

def combineWork : Code .tensor Combined := .cleanup true (.tDeinit d₀) combineLoop

theorem combine_work (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (errors : CheckedErrors allow) (hd : d.Model p rep h ds X) (he : e.Model p rep h ds Y)
    (minus : Bool) (ready : Ready p h g owner ds out) :
    Clean h allow (ResultOf p h owner ds (Elements rep (combined minus X Y)))
      (combineWork.run p fuel (links p fuel f) (out,d,owner,e,minus,()) g) := by
  have track := combine_track p (links p fuel f) g d e out owner minus
    hd.valid.len he.valid.len ready.valid.len
  have start : Built p h owner ds out rep (combined minus X Y) 0 g := ⟨ready,Prefix.empty _ _ _ _⟩
  have run := Stable.three (fuel := fuel) (Built p h owner ds out rep (combined minus X Y))
    (Stopped p h owner ds out allow) _ _ _ combineStore track (m := ds.prod) rfl start
    (fun _ hi _ inv => combine_step fuel law errors hd he minus hi inv)
  rw [combineWork,Code.run,Code.exec,combineLoop,Code.exec]
  apply cleanup
  exact run.map (fun _ h => ⟨h.1,h.2.result⟩) (fun _ _ h => h)

end Ten
end AtgCheck.Zig.Dense
