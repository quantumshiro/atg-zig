import AtgCheck.S16Shorten

/-! The exact finite inequality behind Lemma 16.2. `Lower` is
instantiated using either the whole-plane two-error bound or the cut bound. -/
noncomputable section
namespace AtgCheck.Transfer
open Finset Radix
open scoped Classical ComplexConjugate
variable {X I J : Type} {s t d h : ℕ} {M A H U : ℝ}

open OAI.NumberTheory.Transcendence.Tensor.Robust
variable {q b : ℕ} {ε C : ℝ}

def square [Fintype X] (v : X → ℂ) := ∑ i, ‖v i‖^2

def Lower [Fintype X] (Q : Bound X) (Y : X → ℂ) (q b : ℕ) (E C : ℝ) :=
  ∀ (Z L G : X → ℂ) (u : ℝ), Y = Z+L+G → (∀ i, DivBy (Z i) (-(b:ℤ))) →
    (∀ i, DivBy (G i) q) → square L ≤ E → Q Z u → C ≤ u

theorem real_grid {x : ℂ} {d : ℤ} (h : DivBy x d) : (x.re:ℂ) = x := by
  obtain ⟨a,rfl⟩ := h
  rw [←Radix.average,map_mul,map_intCast,map_zpow₀,map_ofNat]
  ring

theorem remainders {x g l y z : ℂ} (e : x = y+g+l) (hx : DivBy x 0)
    (hg : DivBy g q) (h : ‖(y.re:ℂ)-z‖ ≤ ε) :
    ‖x-g-z‖^2 ≤ 2 * ‖l‖^2 + 2 * ε^2 := by
  have eq : x-g-z = (l.re:ℂ)+((y.re:ℂ)-z) := by
    have h₀ := real_grid hx
    rw [e,Complex.add_re,Complex.add_re,Complex.ofReal_add,Complex.ofReal_add,real_grid hg] at h₀
    rw [e,←h₀]
    ring
  have err : ‖x-g-z‖ ≤ ‖l‖+ε := by
    rw [eq]
    apply (norm_add_le ..).trans
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add (Complex.abs_re_le_norm _) h
  exact (pow_le_pow_left₀ (norm_nonneg _) err 2).trans (by nlinarith [sq_nonneg (‖l‖-ε)])

namespace Products

def errorSq (N m t d h s b : ℕ) (M ε : ℝ) := 2*ε + 2*N*(error m t d h s b M)^2

variable {P : Bound I} {Q : Bound (Entries I t)} [Fintype I] [Fintype J] [Nonempty J]
    (p : Products J P t d h M U)

theorem modular (hp : 0 ≤ M) (hm : M ≤ 2^s) (cost : Laws Q) (powers : Powers P Q)
    (Y G L : Entries I t → ℂ)
    (eq : Y = p.value+G+L) (hy : ∀ i, DivBy (Y i) 0)
    (hg : ∀ i, DivBy (G i) q) (hl : square L ≤ ε)
    (lower : Lower Q Y q b
      (errorSq (Fintype.card (Entries I t)) (Fintype.card J) t d h s b M ε) C) :
    C ≤ U + loss (Fintype.card J) t d s := by
  obtain ⟨Z,price,grid,err⟩ := p.shorten hp hm cost powers b
  refine lower Z (Y-G-Z) G _ (by abel) grid hg ?_ price
  have le : square (Y-G-Z) ≤ ∑ i, (2*‖L i‖^2+2*(error (Fintype.card J) t d h s b M)^2) :=
    sum_le_sum fun i _ => remainders (congrFun eq i) (hy i) (hg i) (err i)
  rw [sum_add_distrib,←Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul] at le
  unfold square at hl
  exact le.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hl
    (by norm_num : (0:ℝ) ≤ 2)) _).trans_eq (by unfold errorSq;ring))

/-- The coefficient count and the price gap from the paper, retaining
all constants. No asymptotic approximations enter this inequality. -/
theorem contradiction {t w g excess slack : ℝ} {m t' d s : ℕ}
    (estimate : t*w - slack ≤ t*(w-g/2)+loss m t' d s)
    (count : Real.logb 2 m ≤ t*g/100+excess)
    (gap : 3*excess + 3*Real.logb 2 (4*((degree t' d*s:ℕ):ℝ)+2) + slack < 47*t*g/100) :
    False := by
  unfold loss at estimate
  linarith

end Products
end AtgCheck.Transfer
