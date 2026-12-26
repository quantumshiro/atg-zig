import AtgCheck.LiftPeel

/-! Lifting a real or complex approximation with small error alone.
Testing after extension of scalars removes the need to round local
maps or form a real decomposition of a complex product. -/
noncomputable section
namespace AtgCheck.Lift
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open Filter Paper
open scoped Classical Pointwise

variable {S X B F : Type} [Fintype X] [Fintype B] [RCLike F]
  {L : Layout S X} {U N : X → F} {T : X → ℚ} {v : Obj ℚ S}
  {q C a p l r d : ℕ} {A : Family L U v q C a} {f : (B → X) → ℚ}

lemma cast_norm {x : ℚ} (hx : Coeff q x) : ‖(x : F)‖ ≤ 2^q := by
  rw [← RCLike.ofReal_ratCast, RCLike.norm_ofReal]
  exact_mod_cast hx.bound

omit [Fintype X] in
lemma bounded (ht : ∀ x, Coeff q (T x)) (e : ∀ x, (T x : F) = U x + N x)
    (hn : ∀ x, ‖N x‖ ≤ ((2:ℝ)^l)⁻¹) (x : X) : ‖U x‖ ≤ 2^(q+1) := by
  have small : ‖N x‖ ≤ 1 := (hn x).trans (inv_le_one_of_one_le₀
    (one_le_pow₀ (by norm_num)))
  rw [show U x = (T x : F) - N x by rw [e]; ring]
  refine (norm_sub_le _ _).trans ((add_le_add (cast_norm (ht x)) small).trans ?_)
  rw [pow_succ,mul_two]
  exact add_le_add le_rfl (one_le_pow₀ (by norm_num))

lemma cancel (kill : Kills f (A.bank d Finset.univ 1)) (N : X → F)
    (s : Finset B) (hs : (Finset.univ \ s).card ≤ d) :
    ∑ x, (f x : F) * ((∏ i ∈ s, U (x i)) * ∏ i ∈ Finset.univ \ s, N (x i)) = 0 := by
  have h := A.group_span s (fun x => (f x : F) * ∏ i ∈ Finset.univ \ s, N (x i)) (by
    intro w hw
    have z := (kill.step (Finset.subset_univ s) hw).short hs
      (fun x => ∏ i ∈ Finset.univ \ s, N (x i))
      (fun x y h => Finset.prod_congr rfl fun i hi => congrArg N (h i hi))
    simpa only [Pi.mul_apply, Rat.cast_mul,mul_comm,mul_left_comm,mul_assoc] using z)
  simpa only [mul_comm,mul_left_comm,mul_assoc] using h

lemma small_word (hx : Fintype.card X ≤ 2^p) (hu : ∀ i, ‖U i‖ ≤ 2^(q+1))
    (hn : ∀ i, ‖N i‖ ≤ ((2:ℝ)^l)⁻¹) (hf : ∀ x, Coeff r (f x)) (s : Finset B)
    (fast : 2*Fintype.card B + (p*Fintype.card B + (r+q*Fintype.card B)) <
      l*(Finset.univ \ s).card) :
    ‖∑ x, (f x : F) * ((∏ i ∈ s, U (x i)) * ∏ i ∈ Finset.univ \ s, N (x i))‖ ≤
      ((2:ℝ)^(Fintype.card B + 1))⁻¹ := by
  let b := Fintype.card B
  let m := (Finset.univ \ s).card
  have word (x : B → X) :
      ‖(f x : F) * ((∏ i ∈ s, U (x i)) * ∏ i ∈ Finset.univ \ s, N (x i))‖ ≤
        2^r * (2^((q+1)*b) * ((2:ℝ)^(l*m))⁻¹) := by
    rw [norm_mul,norm_mul,norm_prod,norm_prod]
    refine mul_le_mul (cast_norm (hf x)) ?_ (by positivity) (by positivity)
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hu (x i))).trans ?_
      rw [Finset.prod_const,← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ s.card_le_univ)
    · refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hn (x i))).trans ?_
      rw [Finset.prod_const,inv_pow,← pow_mul]
  refine (norm_sum_le_of_le _ (fun x _ => word x)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have count : (Fintype.card (B → X) : ℝ) ≤ 2^(p*b) := by exact_mod_cast tuple_count hx
  apply (mul_le_mul_of_nonneg_right count (by positivity)).trans
  rw [← mul_assoc,← mul_assoc,← pow_add,← pow_add,← div_eq_mul_inv,
    div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity),← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  unfold m b
  rw [Nat.add_mul,one_mul]
  omega

theorem absolute (hx : Fintype.card X ≤ 2^p) (ht : ∀ x, Coeff q (T x))
    (eq : ∀ x, (T x : F) = U x + N x) (hn : ∀ x, ‖N x‖ ≤ ((2:ℝ)^l)⁻¹)
    (fast : ∀ m : ℕ, d < 2*m →
      2*Fintype.card B + (p*Fintype.card B + (r+q*Fintype.card B)) < l*m)
    (hf : ∀ x, Coeff r (f x)) (kill : Kills f (A.bank d Finset.univ 1)) :
    ∑ x, f x * ∏ i, T (x i) = 0 := by
  let g (s : Finset B) := ∑ x, (f x : F) *
    ((∏ i ∈ s, U (x i)) * ∏ i ∈ Finset.univ \ s, N (x i))
  have small (s : Finset B) : ‖g s‖ ≤ ((2:ℝ)^(Fintype.card B+1))⁻¹ := by
    by_cases hs : (Finset.univ \ s).card ≤ d
    · unfold g
      rw [cancel kill N s hs,norm_zero]
      positivity
    exact small_word hx (bounded ht eq hn) hn hf s (fast _ (by omega))
  have norm : ‖((↑(∑ x, f x * ∏ i, T (x i) : ℚ)) : F)‖ < 1 := by
    simp only [Rat.cast_sum,Rat.cast_mul,Rat.cast_prod,eq,Finset.prod_add,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (norm_sum_le_of_le _ (fun s _ => small s)).trans_lt ?_
    rw [Finset.sum_const,Finset.card_powerset,Finset.card_univ,nsmul_eq_mul,Nat.cast_pow,
      Nat.cast_ofNat,← div_eq_mul_inv,div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _)
  rw [← RCLike.ofReal_ratCast, RCLike.norm_ofReal] at norm
  apply Whole.small (Whole.sum _ fun x _ => Whole.mul (hf x).whole
    (Whole.prod _ fun i _ => (ht _).whole))
  exact_mod_cast norm

end AtgCheck.Lift
