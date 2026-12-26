import AtgCheck.ZigDecodeLoop

/-! The top-level shape check occurs before any local mutation.
For a matching shape the loop executes at most dims.len iterations. -/
namespace AtgCheck.Zig
open Kernels

namespace Decode

theorem execute {p fuel : ℕ} (hp : 0 < p) (f : Imports) (ds : List ℕ) (n : ℕ) (bs : Buffer ℕ)
    (enough : ds.length ≤ fuel) :
    decode.run p fuel f (ds,n,bs,()) = pack ds n (index ds n bs) := by
  by_cases h : ds.length = bs.length
  · have a := loop hp fuel f ds.reverse [] bs.reverse [] n n (by simpa using h.symm)
      (by simpa using enough)
    simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at a
    have eq : Expr.eval (Γ := Decode) p f (ds,n,bs,())
        (.cmp .ne (.len x0) (.capacity x2)) = .ok false := by
      simp [Expr.eval,Cmp.eval,Ref.read,ok_bind,h]
    rw [index,if_pos h]
    simp only [decode,Fn.run,Cmd.exec,eq,Run.expect_ok,Bool.false_eq_true,if_false]
    exact a
  simp [decode,Fn.run,Cmd.exec,Expr.eval,Ref.read,Cmp.eval,ok_bind,index,h,Run.bind,finish,pack]

lemma scan_success {ds : List ℕ} {bs : Buffer ℕ} (h : bs.length = ds.length)
    (x : ℕ) (out : Buffer ℕ) :
    (scan ds bs x out).2 = .ok () ↔ x < ds.reverse.prod := by
  induction ds generalizing bs x out with
  | nil =>
    have e : bs = [] := List.length_eq_zero_iff.mp h
    subst bs
    simp [scan,Nat.lt_one_iff]
  | cons d ds ih =>
    cases bs with
    | nil => simp at h
    | cons o bs =>
      rw [scan,List.reverse_cons,List.prod_append,List.prod_cons,List.prod_nil,mul_one]
      by_cases q : d = 0
      · simp [q]
      rw [if_neg q,ih (Nat.succ.inj h),Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero q)]

theorem success (ds : List ℕ) (x : ℕ) (bs : Buffer ℕ) :
    (index ds x bs).2 = .ok () ↔ ds.length = bs.length ∧ x < ds.prod := by
  by_cases h : ds.length = bs.length
  · rw [index,if_pos h,scan_success (by simpa using h.symm),List.reverse_reverse]
    exact (and_iff_right h).symm
  simp [index,h]

end Decode
end AtgCheck.Zig
