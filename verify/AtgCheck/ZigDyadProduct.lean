import AtgCheck.ZigDyadBasic

/-! Multiplication and the exactness criterion for division. For
normal operands a failed divisibility check rules out *every* dyadic
expansion of the quotient, irrespective of field widths. -/
set_option maxRecDepth 4096
namespace AtgCheck.Zig.Scalar.Dyad
variable {m n e k : ℤ} {p fuel : ℕ} {x y : Pair} {q r : ℚ}

lemma exists_normal (h : Exact q) : ∃ x, Normal x ∧ value x = q := by
  obtain ⟨⟨a,b⟩,rfl⟩ := h
  by_cases ha : a = 0
  · rw [ha,value_zero]
    exact ⟨_,zero_valid.1,value_zero 0⟩
  exact ⟨_,of_odd (odd_last (bits := a.natAbs) Nat.lt_two_pow_self ha) _,
    value_div a b a.natAbs⟩

lemma value_mul (x y : Pair) :
    value (x.1*y.1,x.2+y.2) = value x * value y := by
  simp only [value,Int.cast_mul,zpow_add₀ (by decide : (2:ℚ) ≠ 0)]
  ring

lemma quotient (hy : y.1 ≠ 0) (hd : y.1 ∣ x.1) :
    value (x.1.tdiv y.1,x.2-y.2) = value x / value y := by
  symm
  rw [div_eq_iff (value_eq_zero.not.mpr hy),← value_mul]
  simp only [Int.tdiv_mul_cancel hd,sub_add_cancel]

theorem exact_div (hx : Normal x) (hy : Normal y) (hz : y.1 ≠ 0) :
    Exact (value x / value y) ↔ y.1 ∣ x.1 := by
  refine ⟨fun h => ?_,fun hd => ⟨_,quotient hz hd⟩⟩
  obtain ⟨z,hn,hv⟩ := exists_normal h
  have eq := (div_eq_iff (value_eq_zero.not.mpr hz)).mp hv.symm
  rw [← value_mul] at eq
  by_cases h0 : z.1 = 0
  · rw [h0,zero_mul,value_zero] at eq
    rw [value_eq_zero.mp eq]
    exact dvd_zero _
  have odd := (hn.odd h0).mul (hy.odd hz)
  have hxy := (unique hx (of_odd odd _)).mp eq
  exact ⟨z.1,(congrArg Prod.fst hxy).trans (mul_comm z.1 y.1)⟩

noncomputable def division (a b : ℚ) : Result Pair := by
  classical
  exact if b = 0 then .error (.err .divisionByZero)
    else if Exact (a/b) then result (a/b) else .error (.err .nonExactDivision)

theorem division_zero (a : ℚ) : division a 0 = .error (.err .divisionByZero) := by
  simp [division]

theorem division_ne (hx : Valid x) (hy : Valid y) (hz : y.1 ≠ 0) :
    division (value x) (value y) =
      if y.1 ∣ x.1 then result (value x / value y) else .error (.err .nonExactDivision) := by
  classical
  simp [division,value_eq_zero.not.mpr hz,exact_div hx.1 hy.1 hz]

lemma exponent_diff (a : SignedFits 32 e) (b : SignedFits 32 k) : SignedFits 33 (e-k) := by
  unfold SignedFits at *
  omega

lemma extend33 (h : SignedFits 33 e) : SignedFits 64 e := by
  unfold SignedFits at *
  omega

lemma exps_add (p : ℕ) (f : Links) (hx : Valid x) (hy : Valid y) :
    (exps .add).eval p f (x,y,()) = .ok (x.2+y.2) := by
  rw [exps,Term.eval,promote _ rfl hx.2.2,ok_bind,promote _ rfl hy.2.2,ok_bind,Binary.eval,
    Integer.eval]
  exact checked (w := .w64) (p := p) (extend33 (exponent_sum hx.2.2 hy.2.2))

lemma exps_sub (p : ℕ) (f : Links) (hx : Valid x) (hy : Valid y) :
    (exps .sub).eval p f (x,y,()) = .ok (x.2-y.2) := by
  rw [exps,Term.eval,promote _ rfl hx.2.2,ok_bind,promote _ rfl hy.2.2,ok_bind,Binary.eval,
    Integer.eval]
  exact checked (w := .w64) (p := p) (extend33 (exponent_diff hx.2.2 hy.2.2))

def MulCorrect (proc : Method AB D) : Prop :=
  ∀ p fuel f (x y : Pair), Valid x → Valid y →
    proc.run p fuel (base p fuel f) (x,y,()) = result (value x * value y)

theorem mul_correct : MulCorrect mul := by
  intro p fuel f x y hx hy
  rw [mul,Method.result]
  change (Code.ret _).result _ _ _ _ = _
  rw [Code.result_ret,← value_mul]
  exact call_normalize (Fraction.product_eval rfl rfl hx.2.1 hy.2.1) (exps_add _ _ hx hy)
    (product_safe hx.2.1 hy.2.1).fits (exponent_sum hx.2.2 hy.2.2)

end AtgCheck.Zig.Scalar.Dyad
