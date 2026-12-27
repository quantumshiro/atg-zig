import AtgCheck.TagRouteCompactor

/-! Consecutive blocking, exact occupancy bounds, padding overhead and a proof that every counted block is nonempty. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Packing
variable {w h b m u v : ℕ}

def slots (n h : ℕ) := if n = 0 then 0 else (n-1)/h+1

lemma slot_le (p : 0 < h) : slots n h ≤ m ↔ n ≤ m*h := by
  by_cases e : n = 0
  · simp [slots,e]
  rw [slots,if_neg e,← Nat.lt_iff_add_one_le,Nat.div_lt_iff_lt_mul p]
  omega

lemma active (p : 0 < h) : m < slots n h ↔ m*h < n :=
  by rw [← not_le,slot_le p,not_le]

lemma cover (n : ℕ) (p : 0 < h) : n ≤ slots n h * h := (slot_le p).mp le_rfl

lemma ordered (e : n ≤ m) (p : 0 < h) : slots n h ≤ slots m h :=
  (slot_le p).mpr (e.trans (cover _ p))

lemma surplus (n h : ℕ) : slots n h * h ≤ n + h := by
  by_cases e : n = 0
  · simp [slots,e]
  rw [slots,if_neg e,add_mul,one_mul]
  exact Nat.add_le_add_right ((Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)) _

lemma eligible (p : 0 < h) (i : Fin n) : i.val / h < slots n h :=
  (Nat.div_lt_iff_lt_mul p).mpr (i.isLt.trans_le (cover n p))

def split (p : 0 < h) (n : ℕ) : Fin n ↪ Fin (slots n h) × Fin h where
  toFun i := (⟨i.val/h,eligible p i⟩,⟨i.val%h,Nat.mod_lt _ p⟩)
  inj' := by
    intro i j e
    have a : i.val/h = j.val/h := congrArg (fun x => x.1.val) e
    have b : i.val%h = j.val%h := congrArg (fun x => x.2.val) e
    exact Fin.ext ((Nat.div_add_mod _ _).symm.trans (by rw [a,b,Nat.div_add_mod]))

lemma first (p : 0 < h) (j : Fin (slots n h)) :
    ∃ i : Fin n, (split p n i).1 = j := by
  refine ⟨⟨j.val*h,(active p).mp j.isLt⟩,Fin.ext (Nat.mul_div_cancel _ p)⟩

end Packing

end AtgCheck.TagRoute
