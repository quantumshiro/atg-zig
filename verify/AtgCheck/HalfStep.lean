import AtgCheck.HalfWidth

/-! A round from the repacking inequalities, bounded contributor lists,
a block recurrence and two budgets per substitution. -/
noncomputable section
namespace AtgCheck.Halving
open Finset Dose
open scoped BigOperators Classical
variable {A B C D R n x m k N X F z y : ℝ} {r : ℕ}
open Repack
variable {W L I K : Type} [Fintype W] [Fintype L] [Fintype I] [Fintype K]
  {d : ℕ} {w : W → L → Fin d → ℝ} {l : W → L → ℝ}
  {f : I → ℝ} {j : I → K → W × L} {a b : ℝ}

namespace Binary
variable (c g q : ℕ)
variable {P S : Type} [Fintype P] [Fintype S]

theorem halve (hn : 0≤n) (hm : 0≤m) (hx : m≤x)
    (rep : Estimates n (power (lanes c g)) (power (spread c g)) x (power c) z l w)
    (u : Uses j b) (t : Local j a m (Function.uncurry l) f)
    (hf : ∀ i, 0≤f i) (ha : 0≤a)
    (h₁ : a*(1+Fintype.card K)≤power g) (h₂ : a^2*Fintype.card K*b≤power g^2)
    (hi lo : S → ℝ) (bound : (Fintype.card S:ℝ) ≤ power q)
    (high : ∀ i, hi i ≤ cutoff c g q * (n*x)) (low : ∀ i, lo i ≤ cutoff c g q * (n*x))
    (count : (∑ i, f i) ≤ ∑ i, (hi i+lo i))
    (E V : ℕ → ℝ) {h : ℝ} (hh : 0≤h) (coeff : h*(blocks c+1)≤power g)
    (start : E 0 = energy w) (pos : ∀ i<blocks c, 0≤V i)
    (step : ∀ i<blocks c, E (i+1)^2 ≤ 1/4*E i^2 +
      h^2*(((size W L:ℝ)*m)^2 + size W L*V i))
    (partition : (∑ i ∈ range (blocks c), V i) ≤ ∑ i, f i^2)
    {d' : ℕ} (w' : P × Fin d' → ℝ) (π : Equiv.Perm (P × Fin d'))
    (stay : Fintype.card P ≤ size W L)
    (finish : arcEnergy w' ≤ E (blocks c)) :
    (∑ i, nodeLoad m w' π i) ≤ n*x/2 ∧ (Fintype.card P:ℝ) ≤ n := by
  have p := schedule c g
  have xp := hm.trans hx
  have nn := mul_nonneg hn xp
  have cost := p.square_cost rep hn xp hx u t hf ha h₁ h₂
  have boundF := combined c g q hi lo nn bound high low count
  have stay' : (Fintype.card P:ℝ) ≤ size W L := by exact_mod_cast stay
  have hk : 0≤(size W L:ℝ) := by positivity
  refine ⟨?_,stay'.trans (p.size hn rep.upper)⟩
  refine p.run nn hm hk (mul_le_mul_of_nonneg_left hx hn) rep.upper stay'
    boundF E V hh coeff ?_ (start.le.trans rep.width) pos step ?_ ?_
  · rw [start]
    exact Real.sqrt_nonneg _
  · exact (mul_le_mul_of_nonneg_left partition hk).trans cost
  · exact (load_limit w' π).trans (by linarith only [finish])

end Binary
end AtgCheck.Halving
