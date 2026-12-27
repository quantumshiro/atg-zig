import AtgCheck.ZigDenseEdit
import Mathlib.Logic.Equiv.Basic

/-! The synchronized row-swap loop loads both elements before
writing either one. Its invariant swaps the two source rows on
the processed columns only. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e out : Mat} {g : Heap K} {allow : Stop → Prop} {P : Heap K → Mat → Prop}
variable {rep : K → R → Prop} {X Y : ℕ → ℕ → R}
variable {k : ℕ} {x y : K}

def swapped (i j : ℕ) (X : ℕ → ℕ → R) (u v : ℕ) := X (Equiv.swap i j u) v

def swapping (i j : ℕ) (X : ℕ → ℕ → R) (k u v : ℕ) :=
  if v < k then swapped i j X u v else X u v

def exchanged (g : Heap K) (d : Mat) (i j k : ℕ) (x y : K) :=
  (g.put d.data (d.slot i k) y).put d.data (d.slot j k) x

structure SwapInv (p : ℕ) (rep : K → R → Prop) (h : Heap K) (d : Mat) (X : ℕ → ℕ → R)
    (i j k : ℕ) (g : Heap K) : Prop where
  edit : Heap.Edit h g d.data
  model : Mat.Model p rep g d (swapping i j X k)

theorem exchange_run (hd : d.Valid p g) (hi : i < d.rows) (hj : j < d.rows) (hk : k < d.cols)
    (hx : g.load (d.window i) k = .ok x) (hy : g.load (d.window j) k = .ok y) :
    g.swap ⟨d.window i,k⟩ ⟨d.window j,k⟩ = (exchanged g d i j k x y,.ok ()) := by
  simp only [Heap.swap,hx,hy,ok_bind,pure,Except.pure,invoke_ok,hd.store_window hi hk,
    Outcome.seq_ok,(hd.put d.data (d.slot i k) y).store_window hj hk]
  rfl

theorem exchange_progress (inv : SwapInv p rep h d X i j k g)
    (hi : i < d.rows) (hj : j < d.rows) (hk : k < d.cols)
    (hx : rep x (X i k)) (hy : rep y (X j k)) :
    SwapInv p rep h d X i j (k+1) (exchanged g d i j k x y) := by
  have live := inv.model.valid
  have edit := inv.edit.trans (Heap.Edit.put g (live.bound hi hk) y)
  have first := live.put d.data (d.slot i k) y
  refine ⟨edit.trans (Heap.Edit.put _ (live.bound hj hk) x),
    first.put _ _ _,?_⟩
  let mid := fun u v => if u = i ∧ v = k then X j k else swapping i j X k u v
  have cells : Mat.Entries rep (g.put d.data (d.slot i k) y) d mid := by
    apply Mat.Entries.put inv.model.entries live hi hk
    · simpa [mid] using hy
    intro u v _ _ hne
    exact if_neg hne
  apply Mat.Entries.put cells first hj hk
  · simpa [swapping,swapped] using hx
  intro u v hu hv hne
  by_cases h₁ : u = i ∧ v = k
  · rcases h₁ with ⟨rfl,rfl⟩
    simp [mid,swapping,swapped]
  rw [show mid u v = swapping i j X k u v from if_neg h₁]
  by_cases hvk : v = k
  · subst v
    have h₃ : u ≠ i := fun e => h₁ ⟨e,rfl⟩
    have h₄ : u ≠ j := fun e => hne ⟨e,rfl⟩
    simp [swapping,swapped,Equiv.swap_apply_of_ne_of_ne h₃ h₄]
  unfold swapping
  split_ifs <;> first | rfl | omega

abbrev Swap : Env := ("x",Kind.address)::("y",Kind.address)::IJ

def swapEntry : Code .unit Swap := .write (.swap d₀ d₁) .done

theorem swap_step (fuel : ℕ) (f : Links K) (hi : i < d.rows) (hj : j < d.rows)
    (hk : k < d.cols) (inv : SwapInv p rep h d X i j k g) :
    let st := (Address.mk (d.window i) k,Address.mk (d.window j) k,d,i,j,())
    Stable true st (SwapInv p rep h d X i j (k+1)) (fun _ _ => False)
      (swapEntry.exec p fuel f (st,g)) := by
  obtain ⟨x,hx,rx⟩ := inv.model.window hi hk
  obtain ⟨y,hy,ry⟩ := inv.model.window hj hk
  simp only [swapEntry,Code.exec,Write.eval,Term.eval,Slot.get,ok_bind,pure,Except.pure,invoke_ok,
    exchange_run inv.model.valid hi hj hk hx hy,Control.accept_ok]
  apply Stable.next
  apply exchange_progress inv hi hj hk
  · simpa [swapping] using rx
  simpa [swapping] using ry

end Mtx
end AtgCheck.Zig.Dense
