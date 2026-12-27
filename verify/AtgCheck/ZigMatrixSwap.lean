import AtgCheck.ZigMatrixSwapStep

/-! All initialized rows, including a zero-width row. The in-place
method computes the row permutation Equiv.swap and changes only
the scalar window of the caller's matrix. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e out : Mat} {g : Heap K} {allow : Stop → Prop} {P : Heap K → Mat → Prop}
variable {rep : K → R → Prop} {X Y : ℕ → ℕ → R}
variable {k : ℕ} {x y : K}

def swapLoop : Code .unit IJ :=
  .zip false "x" "y" (.addresses (.binary .row d₀ d₁)) (.addresses (.binary .row d₀ d₂))
    swapEntry .done

theorem swap_track (fuel : ℕ) (f : Links K) (hd : d.Valid p h) (hi : i < d.rows)
    (hj : j < d.rows) :
    (Source.addresses (.binary .row d₀ d₁) : Source IJ .address).zip
      p h (links p fuel f) (d,i,j,()) (.addresses (.binary .row d₀ d₂)) =
      .ok ((Track.addresses (d.window i)).pair (Track.addresses (d.window j)) (some d.cols)) := by
  simp only [Source.zip,Source.eval,Term.eval,Slot.get,ok_bind,Binary.eval,window fuel f hd hi,
    window fuel f hd hj,pure,Except.pure]
  exact Track.zip_eq rfl rfl

def Exchanged (p : ℕ) (rep : K → R → Prop) (h : Heap K) (d : Mat)
    (X : ℕ → ℕ → R) (i j : ℕ) (g : Heap K) : Prop :=
  Heap.Edit h g d.data ∧ Mat.Model p rep g d (swapped i j X)

theorem swap_loop (fuel : ℕ) (f : Links K) (hd : Mat.Model p rep h d X)
    (hi : i < d.rows) (hj : j < d.rows) :
    Stable false (d,i,j,()) (Exchanged p rep h d X i j) (fun _ _ => False)
      (swapLoop.exec p fuel (links p fuel f) ((d,i,j,()),h)) := by
  have start : SwapInv p rep h d X i j 0 h :=
    ⟨Heap.Edit.refl _ _,hd.valid,hd.entries.congr (by intros; simp [swapping])⟩
  have track := swap_track fuel f hd.valid hi hj
  have scan := Stable.two (fuel := fuel) (SwapInv p rep h d X i j)
    (fun _ _ => False) _ _ swapEntry track (m := d.cols) rfl start
    (fun k hk _ inv => ⟨⟨d.window i,k⟩,⟨d.window j,k⟩,rfl,
      swap_step fuel (links p fuel f) hi hj hk inv⟩)
  rw [swapLoop,Code.exec]
  apply Stable.finish (Γ := IJ) (r := .unit) (s := (d,i,j,()))
  refine scan.map ?_ (fun _ _ he => he)
  rintro z ⟨state,inv⟩
  exact ⟨state,inv.edit,inv.model.valid,inv.model.entries.congr
    (fun u v _ hv => by simp [swapping,hv])⟩

def SwapRowsCorrect (proc : Method IJ .unit) : Prop :=
  ∀ {K R : Type} p fuel (f : Links K) (h : Heap K) (d : Mat) (i j : ℕ)
    (rep : K → R → Prop) (X : ℕ → ℕ → R), Mat.Model p rep h d X → i < d.rows → j < d.rows →
    ∃ g, proc.run p fuel (links p fuel f) (d,i,j,()) h = (g,.ok ()) ∧
      Exchanged p rep h d X i j g

theorem swap_body : swapRows.body =
    Code.guard false (.binary (.cmp .ne) d₁ d₂) swapLoop .done := rfl

theorem swapRows_correct : SwapRowsCorrect swapRows := by
  intro K R p fuel f h d i j rep X hd hi hj
  rw [Method.run,swap_body,Code.run,Code.exec]
  simp only [Term.eval,Slot.get,ok_bind,Binary.eval,Cmp.eval,Run.expect_ok,decide_eq_true_eq]
  by_cases ne : i ≠ j
  · obtain ⟨g,hg,result⟩ := Stable.total (swap_loop fuel f hd hi hj)
    rw [if_pos ne,hg,Run.bind_next]
    exact ⟨g,rfl,result⟩
  rw [if_neg ne]
  have eq := not_not.mp ne
  subst j
  exact ⟨h,rfl,Heap.Edit.refl _ _,hd.valid,hd.entries.congr (by
    intro u v _ _
    simp [swapped])⟩

end Mtx
end AtgCheck.Zig.Dense
