import AtgCheck.ZigRationalProducts

/-! Exact source results for all four binary rational operations.
The operands range over all representable rationals. There is no
assumption that any output or unreduced denominator fits i128. -/
set_option maxRecDepth 4096
namespace AtgCheck.Zig.Scalar
namespace Fraction
variable {n d x y : ℤ} {p fuel : ℕ} {q r : ℚ}

def BinaryCorrect (spec : ℚ → ℚ → Result Pair) (m : Method AB Q) : Prop :=
  ∀ p fuel f (a b : ℚ), 512 ≤ fuel → Representable a → Representable b →
    m.run p fuel (links p fuel f) (pair a,pair b,()) = spec a b

def AddCorrect := BinaryCorrect (fun a b => result (a+b))
def SubCorrect := BinaryCorrect (fun a b => result (a-b))
def MulCorrect := BinaryCorrect (fun a b => result (a*b))
def DivCorrect := BinaryCorrect (fun a b =>
  if b = 0 then .error (.err .divisionByZero) else result (a/b))

private lemma nz (q : ℚ) : (q.den : ℤ) ≠ 0 := (den_pos q).ne'

private theorem fraction_nonzero (n : ℤ) (h : d ≠ 0) :
    fraction n d = result (Rat.divInt n d) := if_neg h

theorem add_correct : AddCorrect add := by
  intro p fuel f a b enough ha hb
  have safe := add_safe (cross_small ha hb) (cross_small hb ha)
  have eq := Rat.divInt_add_divInt a.num b.num (nz a) (nz b)
  rw [recombine,recombine] at eq
  rw [add,Method.result]
  change (Code.ret (r := Q) _).result _ _ _ _ = result (a+b)
  rw [Code.result_ret,eq,← fraction_nonzero _ (mul_ne_zero (nz a) (nz b))]
  refine call_normalized enough ?_ (dens_eval _ _ ha hb) safe (product_safe ha.2 hb.2)
  rw [Term.eval,crossA_eval _ _ ha hb,ok_bind,crossB_eval _ _ ha hb,ok_bind,Binary.eval,
    Integer.eval]
  exact checked (w := .w256) (p := p) safe.fits

theorem sub_correct : SubCorrect sub := by
  intro p fuel f a b enough ha hb
  have safe := sub_safe (cross_small ha hb) (cross_small hb ha)
  have eq := Rat.divInt_sub_divInt a.num b.num (nz a) (nz b)
  rw [recombine,recombine] at eq
  rw [sub,Method.result]
  change (Code.ret (r := Q) _).result _ _ _ _ = result (a-b)
  rw [Code.result_ret,eq,← fraction_nonzero _ (mul_ne_zero (nz a) (nz b))]
  refine call_normalized enough ?_ (dens_eval _ _ ha hb) safe (product_safe ha.2 hb.2)
  rw [Term.eval,crossA_eval _ _ ha hb,ok_bind,crossB_eval _ _ ha hb,ok_bind,Binary.eval,
    Integer.eval]
  exact checked (w := .w256) (p := p) safe.fits

theorem mul_correct : MulCorrect mul := by
  intro p fuel f a b enough ha hb
  have eq := Rat.divInt_mul_divInt (d₁ := (a.den : ℤ)) (d₂ := (b.den : ℤ)) a.num b.num
  rw [recombine,recombine] at eq
  rw [mul,Method.result]
  change (Code.ret (r := Q) _).result _ _ _ _ = result (a*b)
  rw [Code.result_ret,eq,← fraction_nonzero _ (mul_ne_zero (nz a) (nz b))]
  exact call_normalized enough (product_eval rfl rfl ha.1 hb.1) (dens_eval _ _ ha hb)
    (product_safe ha.1 hb.1) (product_safe ha.2 hb.2)

theorem div_correct : DivCorrect div := by
  intro p fuel f a b enough ha hb
  have eq := Rat.divInt_div_divInt a.num a.den b.num b.den
  rw [recombine,recombine] at eq
  rw [div,Method.result]
  change (Code.ret (r := Q) _).result _ _ _ _ =
    if b = 0 then .error (.err .divisionByZero) else result (a/b)
  rw [Code.result_ret]
  refine (call_normalized enough (crossA_eval _ _ ha hb) (product_eval rfl rfl ha.2 hb.1)
    (product_safe ha.1 hb.2) (product_safe ha.2 hb.1)).trans ?_
  simp [fraction,Rat.num_eq_zero,eq]

end Fraction
end AtgCheck.Zig.Scalar
