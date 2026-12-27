import AtgCheck.IslandRamPadding

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! A list of consecutive message words. All mask addresses precede
the workspace. An active bit can be used by two endpoint queries
without a second guess. -/
namespace Messages
open Padding
variable {b n : ℕ}

abbrev Row (b : ℕ) (bad : Fin n → ℕ) := ∀ j, Allowed b (bad j)
def next {α : Type} (f : Fin (n+1) → α) : Fin n → α := fun j => f j.succ

def emit (base : ℕ) : {n : ℕ} → (Fin n → ℕ) → (Fin n → ℕ) → Code
  | 0,_,_ => []
  | _+1,p,v => write base (p 0) (v 0) ++ emit (base+1) (next p) (next v)

def slots : {n : ℕ} → {bad : Fin n → ℕ} → Row b bad → Tape
  | 0,_,_ => []
  | _+1,v,x => choice (x 0) ++ slots (bad:=next v) (fun j => x j.succ)

def store (m : Mem) (base : ℕ) : {n : ℕ} → (Fin n → ℕ) → Mem
  | 0,_ => m
  | _+1,v => store (Function.update m base (v 0)) (base+1) (next v)

variable (m : Mem) (base : ℕ) (u : Fin n → ℕ)

theorem before (i : ℕ) (h : i<base) : store m base u i = m i := by
  induction n generalizing m base with
  | zero => rfl
  | succ n ih =>
    rw [store,ih _ _ _ (by omega),Function.update_of_ne h.ne]

theorem contains (i : Fin n) : store m base u (base+i.val) = u i := by
  induction n generalizing m base with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [store]
    cases i using Fin.cases with
    | zero =>
      rw [before _ _ _ _ (by rw [Fin.val_zero];omega)]
      exact Function.update_self ..
    | succ j =>
      rw [show base+j.succ.val = base+1+j.val by rw [Fin.val_succ];omega,ih]
      rfl

def Fits (m : Mem) (base : ℕ) (addr bad : Fin n → ℕ) :=
  ∀ i, bad i ≠ 0 → addr i < base ∧ m (addr i) = bad i

theorem exact (b : ℕ) {addr bad : Fin n → ℕ} (h : Fits m base addr bad) :
    Exact b (emit base addr bad) (slots (b:=b) (bad:=bad)) (fun _ => 1) (Has m)
      (fun x => Has (store m base (fun j => (x j).1.val))) := by
  induction n generalizing m base with
  | zero =>
    let e : Row b bad ≃ Unit := Equiv.equivPUnit _
    exact (Exact.empty (b:=b) (Has m)).pull e
  | succ n ih =>
    let val (x : Allowed b (bad 0)) := Function.update m base x.1.val
    have tail (x : Allowed b (bad 0)) : Fits (val x) (base+1) (next addr) (next bad) := by
      intro i hn
      obtain ⟨a,c⟩ := h i.succ hn
      refine ⟨a.trans (Nat.lt_succ_self _),?_⟩
      exact (Function.update_of_ne a.ne _ _).trans c
    have top := Padding.exact (atWord:=base) (addr:=addr 0) (bad:=bad 0) (m:=m) b
      (fun k => ⟨(h 0 k).1.ne,(h 0 k).2⟩)
    have pair := top.seq (g:=slots (b:=b) (bad:=next bad)) (w:=fun _ _ => 1)
      (v:=fun x y => Has (store (val x) (base+1) (fun j => (y j).1.val)))
      (fun x => ih _ _ (tail x))
    let e := (Fin.consEquiv (fun j => Allowed b (bad j))).symm
    exact (pair.pull e).change (fun _ => rfl) (fun _ => one_mul _) (fun _ _ a => a)

end Messages
end AtgCheck.IslandRam
