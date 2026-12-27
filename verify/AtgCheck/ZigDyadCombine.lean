import AtgCheck.ZigDyadAlign

/-! All-input addition and subtraction, with calls to the actual
negative and normalization methods. Zero operands take the early
return paths even at the extreme signed exponents. -/
set_option maxRecDepth 4096
namespace AtgCheck.Zig.Scalar.Dyad
variable {m n e k : ℤ} {p fuel : ℕ} {x y : Pair} {q r : ℚ}

def withNeg (p fuel : ℕ) (f : Links) : Links :=
  { f with neg := fun x => neg.run p fuel f (x,()) }

lemma withNeg_call (p fuel : ℕ) (f : Links) (hy : Valid y) :
    (base p fuel (withNeg p fuel f)).neg y = result (-value y) :=
  neg_correct p fuel f y hy

theorem combine_run (p fuel : ℕ) (f : Links) (minus : Bool) (hx : Valid x) (hy : Valid y) :
    combine.run p fuel (base p fuel (withNeg p fuel f)) (x,y,minus,()) =
      result (combineValue minus (value x) (value y)) := by
  change (Code.guard (.binary (.cmpI .eq) (.unary .mantissa s₁) (.lit 0)) (.ret s₀)
    (.guard (.binary (.cmpI .eq) (.unary .mantissa s₀) (.lit 0))
      (.ret (.ite s₂ (.unary .dyNeg s₁) s₁)) common)).result p fuel
        (base p fuel (withNeg p fuel f)) (x,y,minus,()) = _
  simp only [Code.result_guard_return,Term.eval,Ref.read,Unary.eval,ok_bind,Nat.cast_zero,
    signed_zero128,Binary.eval,Cmp.eval,decide_eq_true_eq]
  by_cases hb : y.1 = 0
  · rw [if_pos hb,value_eq_zero.mpr hb]
    cases minus <;> simp [combineValue,stored hx]
  rw [if_neg hb]
  by_cases ha : x.1 = 0
  · rw [if_pos ha,value_eq_zero.mpr ha]
    cases minus <;> simp [combineValue,stored hy,withNeg_call p fuel f hy]
  rw [if_neg ha]
  exact common_eq _ _ _ _ hx hy ha hb

def CombineCorrect (proc : Method ABM D) : Prop :=
  ∀ p fuel f (x y : Pair) (minus : Bool), Valid x → Valid y →
    proc.run p fuel (base p fuel (withNeg p fuel f)) (x,y,minus,()) =
      result (combineValue minus (value x) (value y))

theorem combine_correct : CombineCorrect combine := by
  intro p fuel f x y minus
  exact combine_run p fuel f minus

def arithmetic (p fuel : ℕ) (f : Links) : Links :=
  { f with combine := fun x y minus =>
      combine.run p fuel (base p fuel (withNeg p fuel f)) (x,y,minus,()) }

def AddCorrect (proc : Method AB D) : Prop :=
  ∀ p fuel f (x y : Pair), Valid x → Valid y →
    proc.run p fuel (arithmetic p fuel f) (x,y,()) = result (value x + value y)

def SubCorrect (proc : Method AB D) : Prop :=
  ∀ p fuel f (x y : Pair), Valid x → Valid y →
    proc.run p fuel (arithmetic p fuel f) (x,y,()) = result (value x - value y)

theorem add_correct : AddCorrect add := by
  intro p fuel f x y hx hy
  rw [add,Method.result]
  change (Code.ret _).result _ _ _ _ = _
  rw [Code.result_ret]
  exact combine_run p fuel f false hx hy

theorem sub_correct : SubCorrect sub := by
  intro p fuel f x y hx hy
  rw [sub,Method.result]
  change (Code.ret _).result _ _ _ _ = _
  rw [Code.result_ret]
  exact combine_run p fuel f true hx hy

end AtgCheck.Zig.Scalar.Dyad
