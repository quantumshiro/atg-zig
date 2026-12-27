import AtgCheck.ZigTensorProductStorage

/-! Complete Tensor.product theorem, including inconsistent arities,
checked shape formation, both scalar inputs, all requests, and the
temporary release after either success or a declared error. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}
variable {ds cs es : List ℕ} {x y : K} {g : Heap K}
variable {rep : K → R → Prop} {X Y Z : ℕ → R} {allow : Stop → Prop} {P : Heap K → Tensor → Prop}
variable {vs : List Span} {o : Outcome K Tensor} {err : Stop}

theorem dimension (hd : d.Valid p h ds) {x : Term Γ .tensor}
    (hx : x.eval p h f s = .ok d) : (dim x).eval p h f s = .ok ds.length := by
  rw [dim,Term.eval,Term.eval,hx,ok_bind,Unary.eval,ok_bind,Unary.eval,hd.dims.len]

theorem arity_mismatch (hd : d.Valid p h ds) (he : e.Valid p h es)
    {x y : Term Γ .tensor} (hx : x.eval p h f s = .ok d) (hy : y.eval p h f s = .ok e) :
    (Term.binary (.cmp .ne) (dim x) (dim y)).eval p h f s =
      .ok (decide (ds.length ≠ es.length)) := by
  rw [Term.binary_ok _ (dimension hd hx) (dimension he hy)]
  rfl

def ProductCorrect (proc : Method Args .tensor) : Prop :=
  ∀ {K R : Type} [Ring R] p fuel (f : Links K) (h : Heap K) d e ds es owner
    (allow : Stop → Prop) (rep : K → R → Prop) (X Y : ℕ → R),
    Family.ExactOps p allow rep f.ops → CheckedErrors allow →
    Tensor.Model p rep h d ds X → Tensor.Model p rep h e es Y → ds.length ≤ fuel →
    let y := proc.run p fuel (links p fuel f) (d,owner,e,()) h
    if ds.length ≠ es.length then y = (h,.error (.err .invalidShape))
    else Operation p h owner (paired ds es) allow rep (multiplied ds es X Y) y

theorem product_correct : ProductCorrect product := by
  intro K R inst p fuel f h d e ds es owner allow rep X Y law errors hd he hf
  have test : (Term.binary (.cmp .ne) (dim d₀) (dim d₂) : Term Args _).eval p h
      (links p fuel f) (d,owner,e,()) = .ok (decide (ds.length ≠ es.length)) :=
    arity_mismatch hd.valid he.valid rfl rfl
  dsimp only
  rw [Method.run,product,Code.run_guard_error,test,invoke_ok]
  by_cases ne : ds.length ≠ es.length
  · simp only [decide_eq_true_eq,if_pos ne]
  simp only [decide_eq_true_eq,if_neg ne,Code.run_bind]
  have init : (Call.allocWords d₁ (dim d₀) : Call Args _).eval p
      (links p fuel f) (d,owner,e,()) h = h.alloc owner .index ds.length := by
    rw [← hd.valid.dims.len]
    rfl
  rw [init]
  unfold Operation
  apply Scoped.finish
  apply Scoped.allocated (Heap.Scratch.empty h owner)
  intro v g a len
  exact Scoped.cleanup (Γ := Dim) (code := productDimensions)
    (.next (.next .here)) .here (by decide) (by decide) rfl rfl
    (Fail.checked p h owner (paired ds es) errors)
    (product_dimensions fuel law errors hd he (not_not.mp ne) hf a len)

end Ten
end AtgCheck.Zig.Dense
