import AtgCheck.ZigMatrixAccumulate

/-! One left coefficient in Matrix.mul. The zero test either
justifies the continue or traverses the entire right row. The
latter case maintains a partial dot product at each output cell. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e out : Mat} {g : Heap K} {allow : Stop → Prop} {P : Heap K → Mat → Prop}
variable {rep : K → R → Prop} {X Y : ℕ → ℕ → R}
variable [Ring R] {k : ℕ} {x y z : K}

def weighted (K : Type) (e out : Mat) (k i : ℕ) :=
  (Track.values (K := K) (e.window k)).pair (Track.addresses (out.window i)) (some e.cols)

theorem weighted_track (fuel : ℕ) (f : Links K) (d : Mat) (owner : ℕ) (x : K)
    (he : e.Valid p g) (ho : out.Valid p g)
    (hk : k < e.rows) (hi : i < out.rows) (hc : out.cols = e.cols) :
    (Source.values (.binary .row d₆ d₁) : Source Factor .item).zip p g (links p fuel f)
      (x,k,i,out,d,owner,e,()) (.addresses (.binary .row d₃ d₂)) = .ok (weighted K e out k i) := by
  simp only [Source.zip,Source.eval,Term.eval,Slot.get,ok_bind,Binary.eval,
    window fuel f he hk,window fuel f ho hi,pure,Except.pure]
  exact Track.zip_eq rfl (congrArg some hc)

def weightedLoop : Code .mat Factor :=
  .zip false "y" "z" (.values (.binary .row d₆ d₁)) (.addresses (.binary .row d₃ d₂))
    accumulate .done

theorem weighted_loop (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (errors : CheckedErrors allow) (hi : i < d.rows) (hk : k < e.rows)
    (he : Mat.Model p rep h e Y) (hx : rep x (X i k))
    (initial : Row p h owner d e out rep X Y i k g) :
    Stable true (x,k,i,out,d,owner,e,()) (Row p h owner d e out rep X Y i (k+1))
      (Failed p h owner d e out allow)
      (weightedLoop.exec p fuel (links p fuel f) ((x,k,i,out,d,owner,e,()),g)) := by
  have hr := hi.trans_eq initial.1.rows.symm
  have track := weighted_track fuel f d owner x (ready_transfer initial.1 he).valid
    initial.1.shape hk hr initial.1.cols
  have scan := Stable.two (fuel := fuel) (Terms p h owner d e out rep X Y i k)
    (Failed p h owner d e out allow) _ _ accumulate track (m := e.cols) rfl (start_terms initial)
  rw [weightedLoop,Code.exec]
  apply Stable.finish (Γ := Factor) (r := .mat) (s := (x,k,i,out,d,owner,e,()))
  refine Progress.map (scan ?_) (fun _ h => ⟨h.1,finish_terms h.2⟩) (fun _ _ he => he)
  intro j hj y inv
  obtain ⟨v,hv,rv⟩ := (ready_transfer inv.1 he).window hk hj
  exact ⟨v,⟨out.window i,j⟩,
    Track.pair_fetch (t := Track.values (e.window k)) (u := Track.addresses (out.window i))
      hv rfl _,accumulate_step fuel law errors hi hj hx rv inv⟩

theorem multiply_entry_body : multiplyEntry =
    Code.guard false (.binary .eql d₀ .zero) .again weightedLoop := rfl

theorem multiply_entry (fuel : ℕ) (law : Family.ExactOps p allow rep f.ops)
    (errors : CheckedErrors allow) (hi : i < d.rows) (hk : k < e.rows)
    (he : Mat.Model p rep h e Y) (hx : rep x (X i k))
    (inv : Row p h owner d e out rep X Y i k g) :
    Stable true (x,k,i,out,d,owner,e,()) (Row p h owner d e out rep X Y i (k+1))
      (Failed p h owner d e out allow)
      (multiplyEntry.exec p fuel (links p fuel f) ((x,k,i,out,d,owner,e,()),g)) := by
  obtain ⟨b,hb,eq⟩ := law.eql hx law.zero
  rw [multiply_entry_body,Code.exec]
  simp only [Term.eval,Slot.get,ok_bind,Binary.eval,ops,hb,Run.expect_ok]
  by_cases test : b = true
  · rw [if_pos test,Code.exec]
    exact Stable.skip (skip_row_term inv (eq.mp test))
  rw [if_neg test]
  exact weighted_loop fuel law errors hi hk he hx inv

end Mtx
end AtgCheck.Zig.Dense
