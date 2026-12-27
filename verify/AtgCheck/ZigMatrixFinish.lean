import AtgCheck.ZigMatrixContract

/-! Closing an allocation with a final return, or with errdefer.
An error in any iteration first releases the still-owned output
through the checked deinit method. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e out : Mat} {g : Heap K} {allow : Stop → Prop} {P : Heap K → Mat → Prop}
variable {rep : K → R → Prop} {X Y : ℕ → ℕ → R}

abbrev WithOut (Γ : Env) := ("out",Kind.mat)::Γ

theorem returned (p fuel : ℕ) (f : Links K) (s : Stack K Γ) (h : Heap K) (out : Mat) :
    (Code.ret d₀ : Code .mat (WithOut Γ)).exec p fuel f ((out,s),h) =
      (((out,s),h),.yield out) := rfl

theorem returned_ok (fuel : ℕ) (f : Links K)
    {loop : Run (State K (WithOut Γ)) Mat}
    (run : Stable false (out,s) (fun g => ResultOf p h owner m n P g out)
      (fun _ _ => False) loop) :
    Clean h allow (ResultOf p h owner m n P)
      (output (Γ := WithOut Γ) (r := .mat)
        (Run.bind loop ((Code.ret d₀).exec p fuel f))) := by
  obtain ⟨g,rfl,hg⟩ := Stable.total run
  rw [Run.bind_next,returned]
  exact hg

theorem cleanup (fuel : ℕ) (f : Links K)
    {loop : Run (State K (WithOut Γ)) Mat}
    (run : Stable false (out,s) (fun g => ResultOf p h owner m n P g out)
      (Stopped p h owner m n out allow) loop) :
    Clean h allow (ResultOf p h owner m n P)
      (output (Γ := WithOut Γ) (r := .mat)
        (Control.cleanup true
          (fun s g => (Write.deinit d₀ : Write (WithOut Γ)).eval p (links p fuel f) s g)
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
    have hr : (Write.deinit d₀ : Write (WithOut Γ)).eval p (links p fuel f) (out,s) g =
        (g.retire out.data,.ok ()) := by
      rw [Write.eval,Term.eval,invoke_ok]
      exact release _ _ _ ready.owns
    rw [Run.bind_halt,Control.cleanup_err true _ _ hr]
    exact And.intro allowed ready.fresh.retire

theorem ready_transfer (result : Ready p h g owner m n out) (hd : Mat.Model p rep h d X) :
    Mat.Model p rep g d X := hd.transfer result.fresh.keeps

theorem init_value (g : Heap K) (d : Mat) (x : K) (entries : Mat.Entries Eq g d (fun _ _ => x))
    {v : R} (hx : rep x v) : Mat.Entries rep g d (fun _ _ => v) := by
  intro i j hi hj
  exact ⟨x,Mat.Entry.eq_iff.mp (entries i j hi hj),hx⟩

end Mtx
end AtgCheck.Zig.Dense
