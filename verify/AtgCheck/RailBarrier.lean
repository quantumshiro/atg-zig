import AtgCheck.RailSums

/-! End of Section 15. The controller identity is pointwise. The
correction bound is spatial and holds for every pair of opposite
terminals and every length of the accepting list. -/
noncomputable section
namespace AtgCheck.Rail
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology

variable {K X I J : Type} [RCLike K] [Fintype I] [Fintype J]
variable {n B : ℕ}

variable {j : I → ℤ} {t u c g l : I → X → K}
variable {f y : X → K} {G L : J → X → K}

structure Replay (n : ℕ) (y z a f : X → K) (G L : J → X → K) : Prop where
  branch : ∀ x, z x = y x + f x
  second : ∀ x, f x - a x = (∑ i, G i x) + (∑ i, L i x)
  card : Fintype.card J ≤ 2^n
  high : ∀ i x, Grid 2 (20*n:ℤ) (G i x)
  low : ∀ i x, ‖L i x‖ ≤ ((2:ℝ)^(20*n))⁻¹

theorem recover (hn : 1 ≤ n)
    (h : Batch n B j t u c g l)
    (a : Replay n y (weighted j t) (weighted j u) f G L) (x : X) :
    Grid 2 (-((B+100*n:ℕ):ℤ)) (weighted j c x) ∧
    Grid 2 (20*n:ℤ) (weighted j g x - ∑ i, G i x) ∧
    ‖y x - weighted j c x - (weighted j g x - ∑ i, G i x)‖ ≤ ((2:ℝ)^(18*n))⁻¹ := by
  obtain ⟨eq,hc,hg,hl⟩ := h.split x
  refine ⟨hc,(hg.weaken radix (by omega)).sub (Grid.sum fun i _ => a.high i x),?_⟩
  rw [a.branch] at eq
  have e : y x - weighted j c x - (weighted j g x - ∑ i, G i x) =
      weighted j l x - ∑ i, L i x := by
    linear_combination (norm := abel) eq - a.second x
  have low : ‖∑ i, L i x‖ ≤ ((2:ℝ)^(19*n))⁻¹ :=
    norm_budget a.card (fun i => by rw [show n+19*n=20*n by omega];exact a.low i x)
  have half (b : ℕ) (h : 1+18*n ≤ b) :
      ((2:ℝ)^b)⁻¹ ≤ (2 * 2^(18*n))⁻¹ := by
    rw [← pow_succ']
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [e]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (hl.trans (half _ (by omega))) (low.trans (half _ (by omega)))).trans
  rw [mul_inv_rev]
  linarith

variable {E : Type}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {b : Bundle E}

theorem combined {w : I → b.Index → K} (j : I → ℤ) {r : ℝ}
    (nz : weighted j w ≠ 0) (cost : ∀ i, P (tensorObj b.layout (w i)) ≤ r) :
    P (tensorObj b.layout (weighted j w)) ≤ r + W b.sites * bits I := by
  let := High.patch
  have base := High.basics.all K E
  obtain ⟨p,ep⟩ := base.attains (base.exists_spatial ⟨selectPrice E,selected_distance E⟩)
    (tensorObj b.layout (weighted j w))
  have term (i : I) :
      Fits p.1 (tensorObj b.layout (fun x => w i x * (2:K)^(j i))) r := by
    have le : Fits p.1 (tensorObj b.layout (w i)) r :=
      fun _ => (base.le_P p _).trans (cost i)
    apply le.res
    apply Obj.res_obj.mpr
    exact Layout.res_mul (w i) (b.layout.pure_const _)
  have pay := Fits.sum term (Bundle.On.supp b.on_sites)
  rw [p.wid_eq] at pay
  rw [← ep]
  exact pay (tensorObj_ne.mpr nz)

/-- Explicit finite obstruction. The right side only loses a logarithm
in the denominator budget, and a single selector charge for the sum. -/
theorem barrier (hb : Copy.Opposite E b) (hn : 1 ≤ n) (num : n = Fintype.card b.J)
    {t u c g l : I → b.Index → K} {f : b.Index → K} {G L : J → b.Index → K}
    (h : Batch n B j t u c g l)
    (a : Replay n (b.Y K) (weighted j t) (weighted j u) f G L)
    {r : ℝ} (cost : ∀ i, P (tensorObj b.layout (c i)) ≤ r) :
    2*(n:ℝ) - (r + W b.sites * bits I) ≤
      max 2 (6 * W b.sites) * Poles.overhead (B+100*n:ℕ) n := by
  let Z := weighted j c
  let D := fun x => weighted j g x - ∑ i, G i x
  have hi (x) : Grid 2 (4*n:ℕ) (D x) :=
    (recover hn h a x).2.1.weaken radix (by omega)
  have lo (x) : ‖b.Y K x - Z x - D x‖ ≤ ((2:ℝ)^(4*n))⁻¹ :=
    (recover hn h a x).2.2.trans ((inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_right₀ (by norm_num) (by omega)))
  have forced := Poles.short hb hn num (fun x => (recover hn h a x).1) hi lo
  exact (sub_le_sub_left (combined j (Poles.nonzero hn hi lo) cost) _).trans forced


/-- The threshold is fixed before the opposite pairs, fields, accepted
assignments or prices are chosen. Even a square-root saving is excluded
once the combined binary denominator exponent is at most n². -/
theorem obstruction (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    ∃ N : ℕ, ∀ {n B : ℕ}, N ≤ n → B+100*n ≤ n^2 →
    ∀ {K I J : Type} [RCLike K] [Fintype I] [Fintype J] {b : Bundle E},
    Copy.Opposite E b → n = Fintype.card b.J →
    ∀ {j : I → ℤ} {t u c g l : I → b.Index → K} {f : b.Index → K} {G L : J → b.Index → K},
    Batch n B j t u c g l →
    Replay n (b.Y K) (weighted j t) (weighted j u) f G L →
    ∀ {r : ℝ}, (∀ i, P (tensorObj b.layout (c i)) ≤ r) →
    2*(n:ℝ) - Real.sqrt n < r + W b.sites * bits I := by
  have pos : 0 < 6 * Poles.ceiling E + 2 := by have := Poles.positive (E:=E); positivity
  obtain ⟨N,hN⟩ := Poles.eventual pos
  refine ⟨N+1,?_⟩
  intro n B large small K I J _ _ _ b hb num j t u c g l f G L h a r cost
  have hn : 1 ≤ n := by omega
  have size : max 2 (6*W b.sites) ≤ 6*Poles.ceiling E+2 :=
    max_le (by linarith only [Poles.positive (E:=E)]) (by linarith only [Poles.width hb])
  have oh : 0 ≤ Poles.overhead (B+100*n:ℕ) n :=
    zero_le_one.trans (Poles.logs (Nat.cast_nonneg _) (by exact_mod_cast (show 0<n from hn)))
  have d := (barrier hb hn num h a cost).trans
    (mul_le_mul_of_nonneg_right size oh)
  linarith only [d,hN n (by omega) _ small]

end AtgCheck.Rail
