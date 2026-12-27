import AtgCheck.ZigMatrixShape

/-! Matrix.row returns an alias of exactly the requested complete
row. The raw equation also covers a forged shape, the assertion
failure, overflow in the product, and both slice checks. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e : Mat}

def rowValue (p : ℕ) (d : Mat) (i : ℕ) : Result Span :=
  if i < d.rows then do
    let offset ← check p .ptr (i*d.cols)
    let rest ← d.data.drop offset
    rest.slice 0 d.cols
  else .error (.trap .outOfBounds)

theorem row_raw (p fuel : ℕ) (f : Links K) (h : Heap K) (d : Mat) (i : ℕ) :
    row.run p fuel f (d,i,()) h = (h,rowValue p d i) := by
  by_cases hi : i < d.rows
  · simp only [row,Method.run,Code.run_write,Write.eval,Term.eval,Binary.eval,Unary.eval,
      Slot.get,ok_bind,Cmp.eval,if_true,Code.run_ret,check_zero,
      Bin.eval,rowValue,hi]
    cases check p .ptr (i*d.cols) <;> rfl
  simp only [row,Method.run,Code.run_write,Write.eval,Term.eval,Binary.eval,Unary.eval,
    Slot.get,ok_bind,Cmp.eval,rowValue,hi,if_false]
  rfl

theorem row_value (hd : d.Valid p h) (hi : i < d.rows) : rowValue p d i = .ok (d.window i) := by
  have hs := hd.offset hi
  have ht : i*d.cols+d.cols ≤ d.data.len := (Rect.end_le hi _).trans_eq hd.length.symm
  have h₁ : i*d.cols ≤ d.data.len := by omega
  have h₂ : d.cols ≤ d.data.len-i*d.cols := by omega
  have hc : check p .ptr (i*d.cols) = .ok (i*d.cols) := if_pos hs
  rw [rowValue,if_pos hi,hc,ok_bind,Span.drop,if_pos h₁,ok_bind,Span.slice]
  simp only [Nat.zero_le,h₂,and_self,if_true,Nat.add_zero,Nat.sub_zero]
  rfl

def RowCorrect (proc : Method I .view) : Prop :=
  ∀ {K : Type} p fuel (f : Links K) (h : Heap K) (d : Mat) (i : ℕ),
    proc.run p fuel f (d,i,()) h = (h,rowValue p d i) ∧
    (d.Valid p h → proc.run p fuel f (d,i,()) h =
      (h,if i < d.rows then .ok (d.window i) else .error (.trap .outOfBounds)))

theorem row_correct : RowCorrect row := by
  intro K p fuel f h d i
  rw [row_raw]
  refine ⟨rfl,?_⟩
  intro hd
  by_cases hi : i < d.rows
  · rw [if_pos hi,row_value hd hi]
  rw [if_neg hi,rowValue,if_neg hi]

def withRow (p fuel : ℕ) (f : Links K) : Links K :=
  { f with row := fun h d i => (row.run p fuel f (d,i,()) h).2 }

theorem linked_row (fuel : ℕ) (f : Links K) (hd : d.Valid p h) (i : ℕ) :
    (withRow p fuel f).row h d i =
      if i < d.rows then .ok (d.window i) else .error (.trap .outOfBounds) :=
  congrArg Prod.snd ((row_correct p fuel f h d i).2 hd)

end Mtx
end AtgCheck.Zig.Dense
