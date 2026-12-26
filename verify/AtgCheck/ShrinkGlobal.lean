import AtgCheck.RefinedSlots

/-! The comparison in §10.7 sees two energies for each graph block.
The first placement keeps BC, BN, CN, DM. At equality it wins. -/
namespace AtgCheck.Shrink
open Finset
open scoped Classical
variable {B : Type} {I : B → Type} [Fintype B] [∀ b, Fintype (I b)]

def raw (x : Fin 4 → ℕ) := 10*(x 0)^2 + 20*(x 1)^2 + 6*(x 2)^2 + 5*(x 3)^2

theorem unscale (x : Fin 4 → ℕ) : cost x = 31/80*(raw x:ℝ) := by
  norm_num [cost,raw,mass,Fin.sum_univ_succ]
  rw [show (Fin.succ 2 : Fin 4) = 3 by decide]
  ring

noncomputable section
def report (x : (Σ b, I b) → Fin 4 → ℕ) (b : B) := ∑ i, raw (x ⟨b,i⟩)

theorem recover (x : (Σ b, I b) → Fin 4 → ℕ) :
    (∑ i, cost (x i)) = 31/80*(↑(∑ b, report x b):ℝ) := by
  simp only [unscale, report,Fintype.sum_sigma, ← mul_sum,Nat.cast_sum]

variable (x y : (Σ b, I b) → Fin 4 → ℕ)

def first := (∑ b, report x b) ≤ ∑ b, report y b

def chosen := if first x y then x else y

theorem placement : chosen x y = cheaper x y := by
  have iff : first x y ↔ (∑ i, cost (x i)) ≤ ∑ i, cost (y i) := by
    rw [recover, recover, first,
      mul_le_mul_iff_right₀ (show (0:ℝ)<31/80 by norm_num), Nat.cast_le]
  exact if_congr iff rfl rfl

theorem chosen_le :
    2*(∑ i, cost (chosen x y i)) ≤ ∑ i, (cost (x i) + cost (y i)) := by
  rw [placement]
  exact half x y

theorem refine_all {v f : (Σ b, I b) → ℝ} {h old j m c : ℝ}
    {k : ℕ} (hk : 0<k) (hh : 0 ≤ h) (hj : 0 ≤ j)
    (number : (Fintype.card (Σ b, I b):ℝ)*341 ≤ 256*h)
    (demand_le : (∑ b, ∑ i, v ⟨b,i⟩) ≤ old + 3*Fintype.card (Σ b, I b)/4)
    (rows : ∀ i, 31/80*((raw (x i):ℝ)+raw (y i)) ≤ j*v i+c*(m^2+(f i)^2)) :
    256*k*h*(∑ b, ∑ i, ∑ l, parts k (chosen x y ⟨b,i⟩) l) ≤
      rho j*(h*old) + (rho j*(3*h*Fintype.card (Σ b, I b)/4) +
        512/1023*h*c*(Fintype.card (Σ b, I b)*m^2 +
          ∑ b, ∑ i, (f ⟨b,i⟩)^2) + (256*k*h)^2/4) := by
  have costs (i) : cost (x i) + cost (y i) ≤ j*v i+c*(m^2+(f i)^2) := by
    rw [unscale,unscale,← mul_add]
    exact rows i
  have hdem : (∑ i, v i) ≤ old + 3*Fintype.card (Σ b, I b)/4 := by
    rw [Fintype.sum_sigma]
    exact demand_le
  simpa only [Fintype.sum_sigma,placement] using refined hk hh hj number hdem costs

end
end AtgCheck.Shrink
