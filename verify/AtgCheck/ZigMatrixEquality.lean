import AtgCheck.ZigDenseEquality

/-! Matrix equality compares the shape before reading any data.
On a common shape the row-major quotient and remainder reduce
flat equality to entrywise equality on the rectangle. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e out : Mat} {g : Heap K} {allow : Stop → Prop} {P : Heap K → Mat → Prop}
variable {rep : K → R → Prop} {X Y : ℕ → ℕ → R}

def Same (d e : Mat) (X Y : ℕ → ℕ → R) :=
  d.rows = e.rows ∧ d.cols = e.cols ∧ ∀ i j, i < d.rows → j < d.cols → X i j = Y i j

def flat (d : Mat) (X : ℕ → ℕ → R) (k : ℕ) := X (k/d.cols) (k%d.cols)

theorem flat_eq (hd : d.Valid p h) (hr : d.rows = e.rows) (hc : d.cols = e.cols) :
    (∀ k < d.data.len, flat d X k = flat e Y k) ↔ Same d e X Y := by
  constructor
  · intro hf
    refine ⟨hr,hc,?_⟩
    intro i j hi hj
    have he := hf _ (hd.bound hi hj)
    simpa only [flat,Mat.slot,← hc,Rect.quotient i hj,Rect.remainder i hj] using he
  intro he k hk
  obtain ⟨hu,hl,_⟩ := Rect.split (hk.trans_eq hd.length)
  rw [flat,flat,← hc]
  exact he.2.2 _ _ hu hl

theorem mismatch_eq (p : ℕ) (f : Links K) (h : Heap K) (d e : Mat) :
    (mismatch d₀ d₁ : Term Pair .boolean).eval p h f (d,e,()) =
      .ok (decide (d.rows ≠ e.rows ∨ d.cols ≠ e.cols)) := by
  by_cases hr : d.rows = e.rows <;>
    simp [mismatch,Term.eval,Slot.get,Unary.eval,Binary.eval,ok_bind,Cmp.eval,hr]
  rfl

def EqlCorrect (proc : Method Pair .boolean) : Prop :=
  ∀ {K R : Type} [Ring R] p fuel (f : Links K) (h : Heap K) (d e : Mat)
    (allow : Stop → Prop) (rep : K → R → Prop) (X Y : ℕ → ℕ → R),
    Family.ExactOps p allow rep f.ops → Mat.Model p rep h d X → Mat.Model p rep h e Y →
    ∃ b : Bool, proc.run p fuel f (d,e,()) h = (h,.ok b) ∧ (b = true ↔ Same d e X Y)

theorem eql_body : eql.body =
    Code.guard false (mismatch d₀ d₁) (.ret (.bool false))
      (Equality.compare (.unary .data d₀) (.unary .data d₁)) := rfl

theorem eql_correct : EqlCorrect eql := by
  intro K R inst p fuel f h d e allow rep X Y law hd he
  rw [Method.run,eql_body,Code.run_guard_return,mismatch_eq,invoke_ok]
  by_cases hm : d.rows ≠ e.rows ∨ d.cols ≠ e.cols
  · rw [if_pos (decide_eq_true hm)]
    exact ⟨false,rfl,iff_of_false (by decide)
      (fun h => hm.elim (fun q => q h.1) (fun q => q h.2.1))⟩
  simp only [decide_eq_true_eq,if_neg hm]
  push Not at hm
  have len : d.data.len = e.data.len := by rw [hd.valid.length,he.valid.length,hm.1,hm.2]
  have hv : (Term.unary .data d₀ : Term Pair _).eval p h f (d,e,()) = .ok d.data := rfl
  have hw : (Term.unary .data d₁ : Term Pair _).eval p h f (d,e,()) = .ok e.data := rfl
  obtain ⟨b,hb,eq⟩ := Equality.compare_run (X := flat d X) (Y := flat e Y)
    law fuel hv hw len (fun _ hi => hd.flat hi) (fun _ hi => he.flat hi)
  exact ⟨b,hb,eq.trans (flat_eq hd.valid hm.1 hm.2)⟩

end Mtx
end AtgCheck.Zig.Dense
