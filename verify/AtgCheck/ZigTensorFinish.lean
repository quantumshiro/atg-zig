import AtgCheck.ZigTensorEquality

/-! Each successful output store extends a prefix with a represented
value. An error before the store preserves ownership. The enclosing
errdefer releases both buffers of a partial tensor. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}
variable {ds cs es : List ℕ} {x y : K} {g : Heap K}
variable {rep : K → R → Prop} {X Y Z : ℕ → R} {allow : Stop → Prop} {P : Heap K → Tensor → Prop}

abbrev WithOut (Γ : Env) := ("out",Kind.tensor)::Γ

theorem returned (p fuel : ℕ) (f : Links K) (s : Stack K Γ) (h : Heap K) (out : Tensor) :
    (Code.ret d₀ : Code .tensor (WithOut Γ)).exec p fuel f ((out,s),h) =
      (((out,s),h),.yield out) := rfl

theorem Stopped.make {e : Fault} (a : Ready p h g owner ds d)
    (he : allow (.err e)) : Stopped p h owner ds d allow g (.err e) :=
  ⟨a,he,e,rfl⟩

theorem cleanup (fuel : ℕ) (f : Links K)
    {loop : Run (State K (WithOut Γ)) Tensor}
    (run : Stable false (out,s) (fun g => ResultOf p h owner ds P g out)
      (Stopped p h owner ds out allow) loop) :
    Clean h allow (ResultOf p h owner ds P)
      (output (Γ := WithOut Γ) (r := .tensor)
        (Control.cleanup true
          (fun s g => (Write.tDeinit d₀ : Write (WithOut Γ)).eval p (links p fuel f) s g)
          (Run.bind loop ((Code.ret d₀).exec p fuel (links p fuel f))))) := by
  cases run with
  | @next z hz =>
    obtain ⟨t,g⟩ := z
    obtain ⟨(rfl : t = (out,s)),hg⟩ := hz
    rw [Run.bind_next,returned,Control.cleanup_skip]
    exact hg
  | again e _ => contradiction
  | @halt z e hz =>
    obtain ⟨t,g⟩ := z
    obtain ⟨(rfl : t = (out,s)),ready,allowed,fault,rfl⟩ := hz
    have hr : (Write.tDeinit d₀ : Write (WithOut Γ)).eval p (links p fuel f) (out,s) g =
        (freed g out,.ok ()) := by
      rw [Write.eval,Term.eval,invoke_ok]
      exact release fuel f ready
    rw [Run.bind_halt,Control.cleanup_err true _ _ hr]
    exact And.intro allowed ready.restored

def Built (p : ℕ) (h : Heap K) (owner : ℕ) (ds : List ℕ) (out : Tensor)
    (rep : K → R → Prop) (X : ℕ → R) (i : ℕ) (g : Heap K) :=
  Ready p h g owner ds out ∧ Prefix rep g out.data X i

theorem Built.result (a : Built p h owner ds out rep X ds.prod g) :
    ResultOf p h owner ds (Elements rep X) g out :=
  ⟨a.1,fun i hi => a.2 i (hi.trans_eq a.1.valid.len)⟩

theorem Built.write (inv : Built p h owner ds out rep X i g) (hi : i < ds.prod)
    (errors : CheckedErrors allow) (fuel : ℕ) (ptr : Term Γ .address) (val : Term Γ .item)
    (addr : ptr.eval p g f s = .ok ⟨out.data,i⟩)
    (good : Family.Good allow rep (val.eval p g f s) (X i)) :
    Stable true s (Built p h owner ds out rep X (i+1)) (Stopped p h owner ds out allow)
      ((Code.write (.through ptr val) .done : Code .tensor Γ).exec p fuel f (s,g)) := by
  have bound := hi.trans_eq inv.1.valid.len.symm
  rw [Code.exec,Write.eval]
  dsimp only
  rw [addr,ok_bind]
  rcases classify errors good with ⟨x,hx,r⟩ | ⟨fault,hf,he⟩
  · rw [hx,ok_bind]
    change Stable _ _ _ _ (Control.accept _ (g.store out.data i x) _)
    rw [Heap.store_eq inv.1.valid.live bound,Control.accept_ok,Code.exec]
    exact Stable.next ⟨inv.1.put _ _,inv.2.put inv.1.valid.live bound r⟩
  rw [hf,err_bind,invoke_error,Control.accept_err]
  exact Stable.halt (Stopped.make inv.1 he)

theorem init_value (g : Heap K) (d : Tensor) (x : K)
    (entries : Tensor.Entries Eq g d (fun _ => x)) {v : R} (hx : rep x v) :
    Tensor.Entries rep g d (fun _ => v) := by
  intro i hi
  exact ⟨x,Cell.eq_iff.mp (entries i hi),hx⟩

end Ten
end AtgCheck.Zig.Dense
