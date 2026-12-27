import AtgCheck.ZigGenericDivision

/-! One execution of Ops.pow's while body. The current bit controls
the multiply. The next exponent, after the shift, controls the
square. This last guard prevents a spurious final overflow. -/
set_option maxRecDepth 4096
namespace AtgCheck.Zig.Family.Ops
variable {K R : Type} {p fuel : ℕ} {f : Frame K}

def state (base : K) (n : ℕ) (x r : K) (e : ℕ) : Stack K Power := (e,r,x,base,n,())

def consume (mul : K → K → Result K) (x r : K) (e : ℕ) : Result K :=
  if e%2 ≠ 0 then mul r x else .ok r

def squareIfNeeded (mul : K → K → Result K) (x : K) (e : ℕ) : Result K :=
  if e ≠ 0 then mul x x else .ok x

theorem live_eval (p : ℕ) (f : Frame K) (base : K) (n : ℕ) (x r : K) (e : ℕ) :
    live.eval p f (state base n x r e) = .ok (decide (e ≠ 0)) := by
  simp only [live,state,Term.eval,Slot.get,ok_bind,check_zero,Binary.eval,Cmp.eval]

theorem useBit_eval (hp : 1 < p) (f : Frame K) (base : K) (n : ℕ) (x r : K) (e : ℕ) :
    useBit.eval p f (state base n x r e) = .ok (decide (e%2 ≠ 0)) := by
  simp only [useBit,state,Term.eval,Slot.get,ok_bind,check_zero,check_one (Nat.zero_lt_of_lt hp),
    Binary.eval,Bin.eval,Nat.and_one_is_mod,Cmp.eval]

theorem square_exec (p cap : ℕ) (f : Frame K) (base : K) (n : ℕ) (x r : K) (e : ℕ) :
    square.exec p cap f (state base n x r e) =
      Run.expect (state base n x r e) (squareIfNeeded f.mul x e)
        (fun z => Run.pure (state base n z r e)) := by
  rw [square,Code.exec,live_eval,Run.expect_ok]
  by_cases hz : e = 0
  · subst e
    simp [squareIfNeeded,Code.exec]
  rw [decide_eq_true hz,if_pos rfl,squareIfNeeded,if_pos hz]
  cases h : f.mul x x <;>
    simp [Code.exec,state,Term.eval,ok_bind,Slot.get,Binary.eval,h,Slot.put,Run.pure,Run.bind]

theorem step_exec (hp : 1 < p) (cap : ℕ) (f : Frame K) (base : K) (n : ℕ)
    (x r : K) (e : ℕ) :
    step.exec p cap f (state base n x r e) =
      Run.expect (state base n x r e) (consume f.mul x r e) (fun y =>
        Run.expect (state base n x y (e/2)) (squareIfNeeded f.mul x (e/2))
          (fun z => Run.pure (state base n z y (e/2)))) := by
  have half : ∀ y, (Code.halve .here square).exec p cap f (state base n x y e) =
      square.exec p cap f (state base n x y (e/2)) := by
    intro y
    rw [Code.exec,if_pos hp]
    simp [state,Slot.get,Slot.put,Nat.shiftRight_eq_div_pow]
  rw [step,Code.exec,useBit_eval hp,Run.expect_ok,consume]
  by_cases h : e%2 ≠ 0
  · rw [decide_eq_true h,if_pos rfl,if_pos h]
    have ex : (Term.binary .mul g₁ g₂ : Term Power .data).eval p f
        (state base n x r e) = f.mul r x := rfl
    rw [Code.exec,ex]
    cases he : f.mul r x with
    | error => rfl
    | ok y =>
      change (Code.halve .here square).exec p cap f (state base n x y e) = _
      rw [half,square_exec]
      rfl
  rw [decide_eq_false h,if_neg (by decide : false ≠ true),if_neg h,half,square_exec]
  rfl

end AtgCheck.Zig.Family.Ops
