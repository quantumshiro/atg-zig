import AtgCheck.ZigDensePrefix

/-! Pointwise matrix addition. The synchronized index visits
the two read-only views and a fresh output pointer at the same
linear position. Arithmetic failure stops before the next store. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e out : Mat} {g : Heap K} {allow : Stop → Prop} {P : Heap K → Mat → Prop}
variable {rep : K → R → Prop} {X Y : ℕ → ℕ → R}
variable [Ring R] {k : ℕ} {x y z : K}

def added (X Y : ℕ → ℕ → R) (i j : ℕ) := X i j + Y i j

def SumInv (p : ℕ) (h : Heap K) (owner : ℕ) (d out : Mat)
    (rep : K → R → Prop) (X Y : ℕ → ℕ → R) (k : ℕ) (g : Heap K) : Prop :=
  Ready p h g owner d.rows d.cols out ∧ Prefix rep g out.data (flat d (added X Y)) k

def sumTrack (K : Type) (d e out : Mat) : Track K (K × K × Address) :=
  (Track.values d.data).pair
    ((Track.values e.data).pair (Track.addresses out.data) (some d.data.len)) (some d.data.len)

theorem sum_track (p : ℕ) (f : Links K) (g : Heap K) (d e out : Mat) (owner : ℕ)
    (he : e.data.len = d.data.len) (ho : out.data.len = d.data.len) :
    (Source.values (.unary .data d₁) : Source Out .item).triple p g f (out,d,owner,e,())
      (.values (.unary .data d₃)) (.addresses (.unary .data d₀)) = .ok (sumTrack K d e out) := by
  have pair := Track.zip_eq (t := Track.values (K := K) e.data) (u := Track.addresses out.data)
    (n := d.data.len) (congrArg some he) (congrArg some ho)
  simp only [Source.triple,Source.zip,Source.eval,Term.eval,Slot.get,Unary.eval,ok_bind,
    pure,Except.pure,pair]
  exact Track.zip_eq rfl rfl

theorem sum_store (p fuel : ℕ) (f : Links K) (g : Heap K) (d e out : Mat)
    (owner k : ℕ) (x y : K) :
    let st := (x,y,Address.mk out.data k,out,d,owner,e,())
    sumStore.exec p fuel f (st,g) =
      Run.expect (st,g) (f.ops.add x y) fun z =>
        Control.accept st (g.store out.data k z) (fun _ => Run.pure) := by
  simp only [sumStore,Code.exec,Write.eval,Term.eval,Slot.get,ok_bind,Binary.eval,
    Family.Arithmetic.call]
  cases f.ops.add x y <;> rfl

theorem sum_step (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops) (errors : CheckedErrors allow)
    (hd : Mat.Model p rep h d X) (he : Mat.Model p rep h e Y) (hc : d.cols = e.cols)
    (hl : d.data.len = e.data.len) (hk : k < d.data.len)
    (inv : SumInv p h owner d out rep X Y k g) :
    ∃ x y z, (sumTrack K d e out).fetch k g = .ok (x,y,z) ∧
      Stable true (x,y,z,out,d,owner,e,()) (SumInv p h owner d out rep X Y (k+1))
        (Stopped p h owner d.rows d.cols out allow)
        (sumStore.exec p fuel (links p fuel f) ((x,y,z,out,d,owner,e,()),g)) := by
  have hx := (ready_transfer inv.1 hd).flat hk
  have hy := (ready_transfer inv.1 he).flat (hk.trans_eq hl)
  rw [← hc] at hy
  obtain ⟨x,getX,rx⟩ := hx
  obtain ⟨y,getY,ry⟩ := hy
  refine ⟨x,y,⟨out.data,k⟩,?_,?_⟩
  · unfold sumTrack
    apply Track.pair_fetch getX
    exact Track.pair_fetch getY rfl _
  have hk' := (hk.trans_eq hd.valid.length).trans_eq inv.1.size.symm
  rw [sum_store]
  rw [ops]
  rcases classify errors (law.add rx ry) with ⟨v,hv,rv⟩ | ⟨fault,hf,he⟩
  · rw [hv,Run.expect_ok,Heap.store_eq inv.1.shape.live hk',Control.accept_ok]
    exact Stable.next ⟨inv.1.put _ _,inv.2.put inv.1.shape.live hk' rv⟩
  rw [hf,Run.expect_error]
  exact Stable.halt (Stopped.make inv.1 he)

end Mtx
end AtgCheck.Zig.Dense
