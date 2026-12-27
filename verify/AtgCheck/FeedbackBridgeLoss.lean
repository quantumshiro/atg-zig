import AtgCheck.FeedbackBridgePanel

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology


namespace Bridge
open StageDescent.Series

/-! The log of the support never charges the long duplicated
word. Charge only the active graph messages, a public setting,
one old selector and an accelerator descriptor. -/
open Budget

variable {A B F X : Type} {L : Layout F X} {b : Budget} {n : ℕ}

def allowance (b : Budget) (D : ℕ → ℕ) (n : ℕ) :=
  (b.S n:ℝ)*hp (-0.01) n + b.m n + ((b.m n+1+D n:ℕ):ℝ)

theorem allowance_small (b : Budget) {D : ℕ → ℕ} (h : Slow J (fun n => D n)) :
    Spare (allowance b D) b.X := by
  have msg := b.messages.margin (show (0:ℝ)<512 by norm_num)
    (b.eventual.mono fun n hn => show (b.limit n:ℝ) ≤ 512*b.X n by
      linarith only [hn.range.2.1])
  exact (msg.add (b.valuesX b.steps)).add (b.selector h)

structure Bounded (b : Budget) (n : ℕ) (u : Catalog B X) : Prop where
  header : u.bits ≤ b.D n
  traffic : ∀ i, ((u.jobs i).graph.bits:ℝ) ≤ b.X n + (b.S n:ℝ)*hp (-0.01) n

namespace Bounded
variable {u : Catalog B X} (h : Bounded b n u)
  {c : Controller L A (b.controller n)} {a : Accelerator A X (V n)} {D : ℕ → ℕ}

include h

theorem cost (room : b.D n+1 ≤ b.m n) (short : a.bits ≤ D n)
    (m : Main c a B) (x : X) :
    ((u.plan m).pathCount x:ℝ) ≤ (2:ℝ)^(b.X n + allowance b D n) := by
  let w := b.X n + (b.S n:ℝ)*hp (-0.01) n
  have hw : 0 ≤ w := add_nonneg (b.Xpos _).le (mul_nonneg (Nat.cast_nonneg _) hp_pos.le)
  have p := u.bound m x (w:=⌊w⌋₊) (fun i => Nat.le_floor (h.traffic i))
  have p' : ((u.plan m).pathCount x:ℝ) ≤
      (2:ℝ)^(⌊w⌋₊+(u.bits+(b.m n+1+a.bits))) := by exact_mod_cast p
  apply p'.trans
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hbits : u.bits + (b.m n+1+a.bits) ≤ b.m n + (b.m n+1+D n) :=
    Nat.add_le_add (h.header.trans (Nat.le_of_succ_le room)) (Nat.add_le_add_left short _)
  exact (Nat.cast_add ..).le.trans ((add_le_add (Nat.floor_le hw)
    (Nat.cast_le.mpr hbits)).trans_eq (by
      rw [Nat.cast_add]
      unfold allowance w
      ring))

end Bounded

end Bridge
end AtgCheck.Feedback
