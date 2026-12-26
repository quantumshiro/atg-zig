import AtgCheck.AppColorSplit
import AtgCheck.ZigSign

/-! The machine result of exterior.splitSign is exactly the sign
in the color-block expansion over any field, including characteristic
two. The crossing count uses the upstream upper triangular sum. -/
namespace AtgCheck.Zig
open Kernels
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Sheet upper)
open AtgCheck.Scored

namespace Sign
variable {d n m : ℕ} {K : Type} [Field K]

lemma crosses_eq (k l : Degree (Fin d)) :
    (crosses (List.ofFn k) (List.ofFn l) : Bit) = crossings k l := by
  induction d with
  | zero => simp [crosses,crossings,upper]
  | succ d ih =>
    rw [List.ofFn_succ,List.ofFn_succ,crosses,Nat.cast_add,ih,List.sum_ofFn]
    simp [crossings,upper,Finset.sum_filter,Fin.sum_univ_succ,
      Finset.mul_sum,mul_comm]

lemma cast_sign (k l : Degree (Fin d)) :
    (sign (List.ofFn k) (List.ofFn l) : K) = phase K (crossings k l) := by
  rw [sign,Int.cast_ite,Int.cast_one,Int.cast_neg,Int.cast_one,phase,← crosses_eq]
  simp only [← ZMod.val_eq_zero,ZMod.val_natCast]

def Splice (fnc : Fn Sign (.i .w8)) : Prop :=
  ∀ p fuel f (d n m : ℕ) (K : Type) [Field K] (u : Seed K (Fin d))
      (s : Sheet (Fin d) n) (t : Sheet (Fin d) m),
    let ds := List.ofFn (degree s)
    let es := List.ofFn (degree t)
    ∃ z : ℤ, fnc.run p fuel f (ds,es,()) = ((ds,es,()),.ok z) ∧
      (z = 1 ∨ z = -1) ∧ Scored.signed u (splice s t) =
        Scored.signed u s * Scored.signed u t * (z : K)

theorem splice_correct : Splice splitSign := by
  intro p fuel f d n m K _ u s t ds es
  refine ⟨sign ds es,?_,?_,?_⟩
  · exact (execute p fuel f ds es).trans (by simp [result,ds,es])
  · unfold sign; split <;> simp
  rw [signed_splice,cast_sign]

end Sign
end AtgCheck.Zig
