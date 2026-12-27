import AtgCheck.TagRouteBills

/-! Debit per clipped bit equals the length of its direct core route. All arithmetic is in integer widths before the normalization by nw. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Traffic
open Motif
variable {Z : Type} {w m H L j : ℕ} {P : Params} {U : Rules} {D : Settings}
  {q : I → Atom} {p y r : Ledger I} {u v : I → ℕ}

namespace Post
variable [Fintype I] [Fintype Z]

omit [Fintype Z] in
lemma direct (hn : 0 < n) (hw : 0 < w) (a : I → ℕ) (x : I → ℝ) :
    innerN n x (Ledger.scaled w a)*((n:ℝ)*w) = need x a := by
  rw [innerN,← mul_assoc,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),sum_mul,need]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc,Ledger.scaled,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hw.ne'),mul_comm]

omit [Fintype Z] in
lemma closed (hn : 0 < n) (hw : 0 < w) (a b : I → ℕ) (le : b ≤ a) (x : I → ℝ) :
    innerN n x (Ledger.scaled w a-Ledger.scaled w b)*((n:ℝ)*w) = need x (a-b) := by
  rw [swap_inner,sub_inner,swap_inner,swap_inner _ (Ledger.scaled w b),sub_mul,
    direct hn hw,direct hn hw,need,need,need,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply,Nat.cast_sub (le i),sub_mul]

def settle (hn : 0 < n) (hw : 0 < w) (p : Ledger I) (H : ℕ) :
    Post Z P q n w U p (p.settle q n w H) 0 0 where
  bill := { Bill.empty with closed := p.pending - (p.settle q n w H).pending }
  enough _ := Nat.zero_le _
  flow i := by
    simp only [Ledger.settle,Bill.empty,Pi.zero_apply,Pi.sub_apply]
    omega
  cost := by
    have d := closed hn hw p.pending (fun i => min (w*H^2) (p.pending i))
      (fun _ => min_le_right ..) (Family.top q)
    simp [Bill.value,Bill.empty,Bill.length,Bill.padding,Bill.debit,Bill.axes,
      Bill.more,Ledger.settle,Ledger.load,d]

def add (v : I → ℕ) (p : Ledger I) : Post Z P q n w U p (p.deposit v) v 0 where
  bill := Bill.empty
  enough _ := Nat.zero_le _
  flow _ := by simp [Bill.empty,Ledger.deposit]
  cost := by simp [Bill.more,Bill.empty,Bill.value,Bill.length,Bill.padding,
    Bill.debit,Bill.axes,Ledger.deposit]

def install (hn : 0 < n) (j : ℕ) (p : Ledger I) :
    Post Z P q n w U p (p.pay (P.padding n j)) 0 0 where
  bill := { Bill.empty with pads := j }
  enough _ := Nat.zero_le _
  flow _ := by simp [Bill.empty,Ledger.pay]
  cost := by
    simp [Bill.more,Bill.empty,Bill.value,Bill.length,Bill.padding,
      Bill.debit,Bill.axes,Ledger.pay,Params.padding,← mul_assoc,
      div_mul_cancel₀ _ (show (n:ℝ) ≠ 0 by positivity)]

end Post
end Traffic

end AtgCheck.TagRoute
