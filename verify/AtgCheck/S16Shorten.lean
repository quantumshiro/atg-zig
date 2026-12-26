import AtgCheck.S16Products

/-! Truncation and the upper price bound in Lemma 16.2. The sum
at each nonzero node is taken at two genuine assignments, with
conjugate digits in the second assignment. -/
noncomputable section
namespace AtgCheck.Transfer
open Finset Radix
open scoped Classical ComplexConjugate
variable {X I J : Type} {s t d h : ℕ} {M A H U : ℝ}

open OAI.NumberTheory.Transcendence.Tensor.Robust

namespace Laws
variable {Q : Bound X} [Fintype J] [Nonempty J] (cost : Laws Q)

include cost
theorem average (x y : X → ℂ) (u : ℝ) (hx : Q x u) (hy : Q y u) :
    Q (fun i => (x i+y i)/2) (u+3*Real.logb 2 2) := by
  let v (b : Bool) := if b then y else x
  have h (b) : Q (v b) u := by cases b <;> assumption
  have e : (fun i => (x i+y i)/2) = (2:ℂ)⁻¹ • ∑ b, v b := by
    ext i
    simp [v,div_eq_mul_inv,mul_comm,add_comm]
  rw [e]
  simpa using cost.scale (2:ℂ)⁻¹ (cost.sum h)

theorem extract (D b : ℕ) (w : J → ℂ → X → ℂ) (h : ∀ j z, paired Q (w j z) U) :
    Q (fun i => Radix.extract D b (fun z => ∑ j, w j z i))
      (U+3*(Real.logb 2 (Fintype.card J)+Real.logb 2 (4*(D:ℝ)+2))) := by
  have price (k : Interpolation.Nodes (2*D)) :
      Q (fun i => coefficient D b k * realPart (fun z => ∑ j, w j z i) (node k))
        (U + 3*Real.logb 2 (Fintype.card J) + 3*Real.logb 2 2) := by
    have a := cost.sum (fun j => (h j (node k)).1)
    have c := cost.sum (fun j => (h j (conj (node k))).2)
    have p := cost.scale (coefficient D b k) (cost.average _ _ _ a c)
    simpa [Radix.realPart,Pi.smul_def,Finset.sum_apply] using p
  have e : (fun i => Radix.extract D b (fun z => ∑ j, w j z i)) =
      ∑ k, (fun i => coefficient D b k * realPart (fun z => ∑ j, w j z i) (node k)) :=
    funext fun _ => by rw [Finset.sum_apply];rfl
  rw [e,show 4*(D:ℝ)+2 = 2*(2*(D:ℝ)+1) by ring,
    Real.logb_mul (by norm_num) (by positivity),←add_assoc, mul_add,mul_add,←add_assoc,←add_assoc]
  simpa [Interpolation.Nodes] using cost.sum price

end Laws

namespace Products

def rounding (d s : ℕ) (H A : ℝ) := d * unit s * (H*A^d)
def discarded (d s b : ℕ) (H : ℝ) := H * Radix.mass s^d * unit b

def error (m t d h s b : ℕ) (M : ℝ) :=
  rounding (degree t d) s (mass m t h) (M+1) + discarded (degree t d) s b (mass m t h)

def loss (m t d s : ℕ) :=
  3*(Real.logb 2 m+Real.logb 2 (4*((degree t d*s:ℕ):ℝ)+2))

variable {P : Bound I} {Q : Bound (Entries I t)} [Fintype J] [Nonempty J]
    (p : Products J P t d h M U)

theorem shorten (hp : 0 ≤ M) (hm : M ≤ 2^s) (cost : Laws Q) (powers : Powers P Q) (b : ℕ) :
    ∃ Z : Entries I t → ℂ, Q Z (U+loss (Fintype.card J) t d s) ∧
      (∀ i, DivBy (Z i) (-(b:ℤ))) ∧
      ∀ i, ‖((p.value i).re:ℂ) - Z i‖ ≤ error (Fintype.card J) t d h s b M := by
  obtain ⟨w,hw,e⟩ := p.substituted hp hm cost powers
  refine ⟨_,cost.extract (degree t d*s) b w hw,fun i => integral (e i).digital b,?_⟩
  intro i
  let y := ∑ j, w j 2 i
  apply (norm_sub_le_norm_sub_add_norm_sub _ (y.re:ℂ) _).trans
  apply add_le_add _ (tail (e i).digital b)
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,←Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (e i).error

end Products
end AtgCheck.Transfer
