import AtgCheck.HalfStep

/-! The first moment uses a bound on base growth. The second uses
the count of all positions, including those with zero incident width.
Writing moments without divisions covers empty lists. -/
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

lemma by_base (rep : Estimates n R D x C z l w) (i : W) :
    (Fintype.card W:ℝ)*(∑ p, l i p) ≤ C*(n*x) := by
  have h := rep.first i
  rw [size,Nat.cast_mul,mul_assoc,Fintype.card_mul_expect] at h
  exact h

omit [Fintype J] [Fintype W] in
lemma slice_sum (hl : ∀ i p, 0≤l i p) (h : Local s.get a m (Function.uncurry l) u)
    (ha : 0≤a) (j : J) :
    (∑ p, u (j,p)) ≤ a*(Fintype.card P*m + ∑ i, ∑ t, l (s.base j i) t) := by
  have row (i : K) : (∑ p, l (s.base j i) (s.lane j i p)) ≤ ∑ t, l (s.base j i) t := by
    rw [← sum_image (s.lane j i).injective.injOn]
    exact sum_le_univ_sum_of_nonneg (fun _ => hl _ _)
  have q := sum_le_sum (s:=univ) (fun p _ => h (j,p))
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_comm] at q
  exact q.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (sum_le_sum fun i _ => row i)) ha)

theorem Parameters.first [Nonempty W] (p : Parameters r A B C D R)
    (rep : Estimates n R D x C z l w)
    (hl : ∀ i t, 0≤l i t) (h : Local s.get a m (Function.uncurry l) u)
    (ha : 0≤a) (hn : 0≤n) (hm : 0≤m) (hx : m≤x)
    (stay : Repack.size J P ≤ Repack.size W L)
    (coeff : a*((Fintype.card W:ℝ)+Fintype.card J*Fintype.card K) ≤ A*Fintype.card W)
    (j : J) :
    (Fintype.card J:ℝ)*(∑ t, u (j,t)) ≤ D*(n*x/2) := by
  have m₀ := p.size hn rep.upper
  have s₀ : (Fintype.card J:ℝ)*Fintype.card P ≤ Repack.size W L := by
    rw [← Nat.cast_mul]
    exact_mod_cast stay
  have hX := mul_nonneg hn (hm.trans hx)
  have v : (Fintype.card J:ℝ)*Fintype.card P*m≤C*(n*x) :=
    (mul_le_mul (s₀.trans m₀) hx hm hn).trans (le_mul_of_one_le_left hX p.structural)
  have r₀ := sum_le_sum (s:=univ) (fun i _ => by_base rep (s.base j i))
  rw [← mul_sum,sum_const,card_univ,nsmul_eq_mul] at r₀
  have e := mul_le_mul_of_nonneg_left (slice_sum hl h ha j)
    (show 0≤(Fintype.card W:ℝ)*Fintype.card J by positivity)
  have c := mul_le_mul_of_nonneg_right coeff (mul_nonneg p.positive.2.1.le hX)
  apply le_of_mul_le_mul_left _ (show 0<(Fintype.card W:ℝ) by positivity)
  linarith only [e,c,mul_le_mul_of_nonneg_left v
    (show 0≤a*Fintype.card W by positivity), mul_le_mul_of_nonneg_left r₀
    (show 0≤a*Fintype.card J by positivity),
    mul_le_mul_of_nonneg_right p.means (mul_nonneg (Nat.cast_nonneg (Fintype.card W)) hX)]

theorem Parameters.second [Nonempty K] (p : Parameters r A B C D R)
    (rep : Estimates n R D x C z l w)
    (hl : ∀ i t, m≤l i t) (h : Local s.get a m (Function.uncurry l) u)
    (hu : ∀ j, 0≤u j) (uses : Uses s.get b)
    (ha : 0≤a) (hn : 0≤n) (hm : 0≤m) (hx : m≤x)
    (stay : Repack.size J P ≤ Repack.size W L)
    (coeff : (2*a)^2*Fintype.card K*b ≤ A^2) :
    (Repack.size J P:ℝ)*(∑ j, (u j)^2) ≤ (D*(n*x/2))^2 := by
  have e := Dose.second uses h ha hm (fun v => hl v.1 v.2) hu
  rw [Fintype.sum_prod_type (fun v : W × L => (Function.uncurry l v)^2)] at e
  have cap := e.trans (mul_le_mul_of_nonneg_right coeff
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  have est : (Repack.size W L:ℝ)*(∑ j, (u j)^2) ≤ (A*C*(n*x))^2 := by
    have v := mul_le_mul_of_nonneg_left cap (show 0≤(Repack.size W L:ℝ) by positivity)
    simp only [Function.uncurry_apply_pair] at v
    linarith only [v,mul_le_mul_of_nonneg_left rep.second (sq_nonneg A)]
  have hX := mul_nonneg hn (hm.trans hx)
  have ha' := p.positive.1
  have hc := p.positive.2.1
  refine le_trans (mul_le_mul_of_nonneg_right
    (show (Repack.size J P:ℝ) ≤ Repack.size W L by exact_mod_cast stay)
    (sum_nonneg fun _ _ => sq_nonneg _)) (est.trans ?_)
  apply pow_le_pow_left₀ (mul_nonneg (by positivity) hX) _ 2
  linarith only [mul_le_mul_of_nonneg_right p.means hX]

end AtgCheck.Halving
