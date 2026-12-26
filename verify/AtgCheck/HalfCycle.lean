import AtgCheck.HalfAgain

/-! Combine the energy, both correction classes, incidence estimates,
double counting and the two moment bounds into one induction step. -/
noncomputable section
namespace AtgCheck.Halving
open Finset Dose
open scoped BigOperators Classical
variable {A B C D R n x m k N X F z y : ℝ} {r : ℕ}
open Repack
variable {W L I K : Type} [Fintype W] [Fintype L] [Fintype I] [Fintype K]
  {d : ℕ} {w : W → L → Fin d → ℝ} {l : W → L → ℝ}
  {f : I → ℝ} {j : I → K → W × L} {a b : ℝ}
variable {J P : Type} [Fintype J] [Fintype P] {s : Slices W J K L P} {u : J × P → ℝ}
namespace Binary
variable (c g q : ℕ)
variable {S T : Type} [Fintype S] [Fintype T]

theorem cycle [Nonempty W] [Nonempty T] (hn : 0≤n) (hm : 0≤m) (hx : m≤x)
    (rep : Estimates n (power (lanes c g)) (power (spread c g)) x (power c) z l w)
    (use : Uses j b) (t : Local j a m (Function.uncurry l) f)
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
    {d' : ℕ} (w' : (J × P) × Fin d' → ℝ) (π : Equiv.Perm ((J × P) × Fin d'))
    (stay : size J P ≤ size W L)
    (finish : arcEnergy w' ≤ E (blocks c)) (hw : ∀ e, 0 ≤ w' e)
    (hl : ∀ i t, m≤l i t)
    {s' : Slices W J T L P} {a' b' : ℝ}
    (hist : Local s'.get a' m (Function.uncurry l) (nodeLoad m w' π))
    (reuse : Uses s'.get b') (ha' : 0≤a')
    (first : a'*((Fintype.card W:ℝ)+Fintype.card J*Fintype.card T) ≤ power g*Fintype.card W)
    (second : (2*a')^2*Fintype.card T*b' ≤ power g^2) :
    Budget m (power (spread c g)) (n*x/2) (nodeLoad m w' π) ∧ (size J P:ℝ) ≤ n := by
  have k : Fintype.card (J × P) ≤ size W L := (Fintype.card_prod ..).le.trans stay
  obtain ⟨total,size'⟩ := halve c g q hn hm hx rep use t hf ha h₁ h₂ hi lo bound
    high low count E V hh coeff start pos step partition w' π k finish
  rw [Fintype.card_prod] at size'
  exact ⟨(schedule c g).update rep hl hist (nodeLoad_min π hw) reuse ha'
    hn hm hx stay first second total,size'⟩

end Binary
end AtgCheck.Halving
