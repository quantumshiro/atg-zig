import AtgCheck.ZigTensorProductStep
import AtgCheck.ZigTensorOperation

/-! The complete result loop visits every row-major output address
once. The private dimensions are available until the end of the
traversal, including the deinitializer on an arithmetic error. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}
variable {ds cs es : List ℕ} {x y : K} {g : Heap K}
variable {rep : K → R → Prop} {X Y Z : ℕ → R} {allow : Stop → Prop} {P : Heap K → Tensor → Prop}
open Split
variable {u t z : List Site} {digit : Site} {ptr : Address}
variable [Ring R]

def productTrack (K : Type) (out : Tensor) : Track K (Address × ℕ) :=
  (Track.addresses out.data).pair Track.counter (some out.data.len)

theorem product_track (p : ℕ) (f : Links K) (g : Heap K) (out : Tensor) (s : Stack K Dim) :
    (Source.addresses (.unary .tData d₀) : Source Product .address).zip p g f (out,s)
      .counter = .ok (productTrack K out) := by
  simp only [Source.zip,Source.eval,Term.eval,Slot.get,Unary.eval,ok_bind,pure,Except.pure]
  exact Track.zip_counter _

def productWork : Code .tensor Product := .cleanup true (.tDeinit d₀) productLoop

theorem product_work (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (errors : CheckedErrors allow) (hd : d.Model p rep h ds X) (he : e.Model p rep h es Y)
    (hv : h.Words v (paired ds es)) (same : ds.length = es.length)
    (hf : ds.length ≤ fuel) (ready : Ready p h g owner (paired ds es) out) :
    Clean h allow (ResultOf p h owner (paired ds es) (Elements rep (multiplied ds es X Y)))
      (productWork.run p fuel (links p fuel f) (out,v,d,owner,e,()) g) := by
  have track := product_track p (links p fuel f) g out (v,d,owner,e,())
  let inv := Built p h owner (paired ds es) out rep (multiplied ds es X Y)
  have start : inv 0 g := ⟨ready,Prefix.empty _ _ _ _⟩
  have count : (productTrack K out).count = some (paired ds es).prod :=
    congrArg some ready.valid.len
  have run := Stable.two (fuel := fuel) inv
    (Stopped p h owner (paired ds es) out allow) _ _ productEntry track count start
    (fun i hi _ a => ⟨⟨out.data,i⟩,i,rfl,product_visit (f := links p fuel f)
      fuel law errors hd he hv same hf hi a⟩)
  rw [productWork,Code.run,Code.exec,productLoop,Code.exec]
  apply cleanup
  exact run.map (fun _ h => ⟨h.1,Built.result h.2⟩) (fun _ _ h => h)

theorem product_valid (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (errors : CheckedErrors allow) (hd : d.Model p rep h ds X) (he : e.Model p rep h es Y)
    (hv : h.Words v (paired ds es)) (same : ds.length = es.length)
    (hf : ds.length ≤ fuel) (shape : Shape p (paired ds es)) (owner : ℕ) :
    Produces p h owner (paired ds es) allow (Elements rep (multiplied ds es X Y))
      (productStorage.run p fuel (links p fuel f) (v,d,owner,e,()) h) := by
  have src : productStorage =
      Code.bind "out" true (.tInit d₂ (.unary .frozen d₀)) productWork := rfl
  rw [src,Code.run_bind]
  change Produces _ _ _ _ _ _ (((links p fuel f).tInit owner v h).seq _)
  rw [allocate fuel f owner shape hv]
  apply launch owner shape hv
  exact fun _ _ ready _ => product_work fuel law errors hd he hv same hf ready

end Ten
end AtgCheck.Zig.Dense
