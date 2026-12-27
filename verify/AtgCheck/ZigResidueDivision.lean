import AtgCheck.ZigResiduePower
import Mathlib.FieldTheory.Finite.Basic

/-! PrimeField.div computes its inverse through the actual Ops(F).pow
loop, including modulus two. Calling it with a zero representative
instead takes the early DivisionByZero branch. -/
namespace AtgCheck.Zig.Family.Residue
variable {p fuel m : ℕ} {x y : ℕ} {a b : ZMod m}

def divisionFrame (p fuel m : ℕ) (d : Divide) : Frame ℕ :=
  { linked p fuel m with
    primeMul := (frame p fuel m d).supplied.mul
    primePow := (Ops.methods p fuel (frame p fuel m d)).pow }

theorem div_body (p fuel : ℕ) (f : Frame ℕ) (x y : ℕ)
    (h : 2 ≤ f.modulus) (hf : Fits p (f.modulus-2)) :
    div.run p fuel f (x,y,()) =
      if y = 0 then .error (.err .divisionByZero)
      else f.primePow y (f.modulus-2) >>= fun z => f.primeMul x z := by
  have hc : check p .ptr (f.modulus-2) = .ok (f.modulus-2) := if_pos hf
  simp only [div,Method.run,Code.result_guard_error,Code.result_ret,Term.eval,Slot.get,
    Binary.eval,Unary.eval,Trial.check2,check_zero,ok_bind,Cmp.eval,decide_eq_true_eq,
    Bin.eval,if_pos h,hc]

lemma inverse [Fact m.Prime] (hb : b ≠ 0) : b^(m-2) = b⁻¹ := by
  have h := (Fact.out : m.Prime).two_le
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ,show m-2+1 = m-1 by omega]
  exact ZMod.pow_card_sub_one_eq_one hb

def DivCorrect (proc : Method AB .field) : Prop :=
  ∀ p fuel m [Fact m.Prime] (d : Divide) (a b : ZMod m), Fits 32 m → 32 ≤ p → p ≤ fuel →
    proc.run p fuel (divisionFrame p fuel m d) (a.val,b.val,()) =
      if b = 0 then .error (.err .divisionByZero) else .ok (a/b).val

theorem div_correct : DivCorrect div := by
  intro p fuel m prime d a b hm hp hf
  have h2 := prime.out.two_le
  let : Fact (1 < m) := ⟨prime.out.one_lt⟩
  have hx : Fits p (m-2) := (lt_of_le_of_lt (Nat.sub_le m 2) hm).trans_le
    (Nat.pow_le_pow_right (by decide) hp)
  rw [div_body _ _ _ _ _ h2 hx]
  simp only [ZMod.val_eq_zero,show (divisionFrame p fuel m d).modulus = m from rfl]
  by_cases hz : b = 0
  · rw [if_pos hz,if_pos hz]
  rw [if_neg hz,if_neg hz]
  have hpow : (divisionFrame p fuel m d).primePow b.val (m-2) = .ok (b^(m-2)).val :=
    powered (by omega) hf hm d b hx
  have hmul : ∀ c : ZMod m, (divisionFrame p fuel m d).primeMul a.val c.val = .ok (a*c).val :=
    fun c => by simpa only [divisionFrame,frame,operation] using mul_correct p fuel m a c hm
  rw [hpow,ok_bind,hmul,inverse hz,div_eq_mul_inv]

end AtgCheck.Zig.Family.Residue
