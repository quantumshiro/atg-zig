import AtgCheck.S16Bulk

/-! Both truncation errors with the explicit exponents of Theorem
16.4, including the case when the number of exceptions is zero. -/
noncomputable section
namespace AtgCheck.Transfer
open NumberField Module OAI.NumberTheory.Transcendence Arith Filter Finset
open scoped NumberField Classical ComplexConjugate
variable {K I : Type} [Field K] [NumberField K] [Fintype I]

open OAI.NumberTheory.Transcendence.TensorRate.Copy Multiplier
open NumberField.InfinitePlace
open Tensor Tensor.Robust


variable {P : Bound I} {d h q k t : ℕ} {M w g H A Q U δ e ε : ℝ}
variable {X Y : I → ℂ} {x y : I → K}

namespace Arch

lemma upper {u : ℝ} (h : 0 ≤ u) : (2:ℝ)^(-u) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)

lemma tail (k t : ℕ) (hx : fro X ≤ (2:ℝ)^H) (hy : fro (Y-X) ≤ (2:ℝ)^(-Q))
    (hh : 0 ≤ H) (hq : 0 ≤ Q) :
    fro (ideal Y t - Power.corrected t k X Y) ≤ (2:ℝ)^(t+H*t-((k:ℝ)+1)*Q) := by
  let x := fun _ : Fin t => X
  let y := fun _ : Fin t => Y-X
  have eq : ideal Y t = tensor (x+y) := by
    simp [ideal,x,y,Pi.add_def]
  rw [eq,Power.corrected]
  apply (Power.tail k (x:=x) (y:=y) (Real.one_le_rpow (by norm_num) hh)
    (fun _ => hx) (fun _ => hy) (by positivity) (upper hq)).trans_eq
  rw [←Real.rpow_mul_natCast (by norm_num),←Real.rpow_mul_natCast (by norm_num),
    ←Real.rpow_natCast,←Real.rpow_add (by norm_num),←Real.rpow_add (by norm_num)]
  push_cast
  congr 1
  ring

lemma to_target (t k : ℕ) (hy : fro Y ≤ (2:ℝ)^H) (hx : fro (Y-X) ≤ (2:ℝ)^(-Q))
    (hh : 0 ≤ H) (hq : 0 ≤ Q) :
    fro (ideal Y t - Power.corrected t k X Y) ≤ (2:ℝ)^(t+(H+1)*t-((k:ℝ)+1)*Q) :=
  tail k t (one_double hy hx hq hh) hx (by linarith) hq

lemma plain (t : ℕ) (hy : fro Y ≤ (2:ℝ)^H) (hx : fro (Y-X) ≤ (2:ℝ)^(-Q))
    (hh : 0 ≤ H) (hq : 0 ≤ Q) :
    fro (ideal Y t - ideal X t) ≤ (2:ℝ)^(t+(H+1)*t-Q) := by
  have eq : Power.corrected t 0 X Y = ideal X t := by
    have e : Power.small t 0 = {∅} := by ext; simp
    simp [Power.corrected,Power.truncate,e,Power.term,ideal]
  simpa only [eq,Nat.cast_zero,zero_add,one_mul] using to_target t 0 hy hx hh hq

omit [NumberField K] in
theorem save (hx : Bulk x H) (hy : Bulk y H) (σ : Trace.Emb K)
    (he : fro (σ ∘ x - X) ≤ (2:ℝ)^(-Q)) (hh : 2 ≤ H) (hq : 0 ≤ Q) :
    fro (σ ∘ Power.corrected t (Power.limit g t) x y -
      Power.selected t (Power.limit g t) (σ ∘ x) (σ ∘ y) X) ≤
      (2:ℝ)^(3*t*H-g^2*t*Q) := by
  let k := Power.limit g t
  rw [show σ ∘ Power.corrected t (Power.limit g t) x y =
    Power.corrected t k (σ ∘ x) (σ ∘ y) from funext (Power.map σ t k x y)]
  have small : fro X ≤ (2:ℝ)^(2*H-1) := by
    rw [show 2*H-1 = 2*H-2+1 by ring]
    exact one_double (hx σ) he hq (by linarith)
  apply (Power.selected_tail t k (Real.one_le_rpow (by norm_num) (by linarith : 0 ≤ 2*H-1))
    (diff hx hy σ) small he (by positivity) (upper hq)).trans
  rw [←Real.rpow_mul_natCast (by norm_num),←Real.rpow_mul_natCast (by norm_num),
    ←Real.rpow_natCast,←Real.rpow_add (by norm_num),←Real.rpow_add (by norm_num),
    ←Real.rpow_add (by norm_num)]
  push_cast
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h : g^2*t ≤ (k:ℝ)+1 := (Power.above g t).le
  nlinarith [mul_le_mul_of_nonneg_right h hq]

end Arch
end AtgCheck.Transfer
