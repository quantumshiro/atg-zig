import AtgCheck.ZigGenericKernel
import Mathlib.Data.Nat.Prime.Basic

/-! Exact source checks for the compile-time filter isPrime. The
odd trial divisor is compared to n / d, so the source never has
to form an overflowing square. -/
namespace AtgCheck.Zig.Family.Trial
variable {K : Type} {n d p fuel : ℕ}

def Before (n d : ℕ) : Prop := ∀ j, 2 ≤ j → j < d → ¬ j ∣ n

lemma start (h : n%2 = 1) : Before n 3 := by
  intro j hj h3
  have e : j = 2 := by omega
  rw [e,Nat.dvd_iff_mod_eq_zero]
  omega

lemma advance (h : n%2 = 1) (hd : d%2 = 1) (hb : Before n d) (hf : ¬ d ∣ n) :
    Before n (d+2) := by
  intro j hj hu hdiv
  by_cases hl : j < d
  · exact hb j hj hl hdiv
  by_cases he : j = d
  · exact hf (he ▸ hdiv)
  have even : 2 ∣ j := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have := Nat.mod_eq_zero_of_dvd (even.trans hdiv)
  omega

lemma bounded (h : Fits 32 n) : n.sqrt < 65536 :=
  Nat.sqrt_lt.mpr (h.trans_eq (by decide))

lemma check2 (p : ℕ) : check p .w32 2 = .ok 2 :=
  if_pos (by change 2 < 2^32; decide)

lemma check3 (p : ℕ) : check p .w32 3 = .ok 3 :=
  if_pos (by change 3 < 2^32; decide)

theorem guard_eq (p : ℕ) (f : Frame K) (n : ℕ) :
    guard.eval p f (n,()) = .ok (decide (n < 2 ∨ n%2 = 0)) := by
  by_cases h : n < 2 <;>
    simp [guard,Term.eval,Slot.get,ok_bind,check2,check_zero,Binary.eval,Cmp.eval,Bin.eval,h]
  rfl

theorem live_eq (p : ℕ) (f : Frame K) (n : ℕ) (hd : 0 < d) :
    live.eval p f (d,n,()) = .ok (decide (d ≤ n.sqrt)) := by
  simp only [live,Term.eval,Slot.get,ok_bind,Binary.eval,Cmp.eval,Bin.eval,if_neg hd.ne',
    Nat.le_div_iff_mul_le hd,Nat.le_sqrt]

theorem step_eq (p cap : ℕ) (f : Frame K) (h : Fits 32 n) (hd : d ≤ n.sqrt) :
    step.exec p cap f (d,n,()) = Run.pure (d+2,n,()) := by
  have hl := bounded h
  have hc : check p .w32 (d+2) = .ok (d+2) := if_pos (by change d+2 < 2^32; omega)
  simp only [step,Code.exec,Term.eval,Slot.get,check2,Run.expect_ok,hc,Slot.put]

theorem test_eq (p cap : ℕ) (f : Frame K) (n : ℕ) (hd : 0 < d) :
    test.exec p cap f (d,n,()) =
      if d ∣ n then ((d,n,()),.yield false) else Run.pure (d,n,()) := by
  simp only [test,Code.exec,Term.eval,Slot.get,ok_bind,Binary.eval,Cmp.eval,Bin.eval,
    if_neg hd.ne',check_zero,Run.expect_ok,decide_eq_true_eq,← Nat.dvd_iff_mod_eq_zero,
    Run.bind_yield]

end AtgCheck.Zig.Family.Trial
