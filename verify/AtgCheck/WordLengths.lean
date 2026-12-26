import OAI.NumberTheory.Transcendence.Tensor.Price.Sums
import Mathlib.Tactic.Linarith

/-! Kraft's inequality from polynomially many word types, followed by
the entropy bound for arbitrary real weights. No rounding of the
probability vector and no asymptotic factorial estimate are needed. -/
noncomputable section
namespace AtgCheck.Readable
open OAI.NumberTheory.Transcendence.Tensor Filter Finset
open scoped Classical
variable {J : Type} [Fintype J]

lemma kraft (r : J → ℝ)
    (bound : ∀ {n : ℕ} (f : Fin n → J), bits {g // wordType g = wordType f} ≤ ∑ i, r (f i)) :
    ∑ j, (2:ℝ)^(-r j) ≤ 1 := by
  let x := ∑ j, (2:ℝ)^(-r j)
  by_contra! bad
  have pos : 1 < x := bad
  have lg : 0 < Real.logb 2 x := Real.logb_pos (by norm_num) pos
  obtain ⟨n,hn,poly⟩ := ((eventually_gt_atTop 0).and
    (eventually_bits_types J (half_pos lg))).exists
  let W (f : Fin n → J) := (2:ℝ)^(-(∑ i, r (f i)))
  have small (t : J → Fin (n+1)) : (∑ g : {g // wordType g = t}, W g.val) ≤ 1 := by
    by_cases h : ∃ f, wordType f = t
    · obtain ⟨f,rfl⟩ := h
      have eq (g : {g // wordType g = wordType f}) : W g.val = W f := by
        obtain ⟨e,he⟩ := perm_of_wordType_eq g.property
        have p : (∑ i, r (g.val i)) = ∑ i, r (f i) :=
          Fintype.sum_equiv e _ _ fun i => congrArg r (he i).symm
        simp only [W,p]
      have : Nonempty {g // wordType g = wordType f} := ⟨⟨f,rfl⟩⟩
      simp only [eq,sum_const,card_univ,nsmul_eq_mul]
      unfold W
      rw [Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ)),
        ← div_eq_mul_inv]
      rw [div_le_iff₀ (by positivity),one_mul]
      exact (bits_le_iff _ _).mp (bound f)
    have : IsEmpty {g // wordType g = t} := ⟨fun i => h ⟨i.val,i.property⟩⟩
    simp
  have upper : x^n ≤ (2:ℝ)^(Real.logb 2 x / 2 * n) := by
    calc
      _ = ∑ f : Fin n → J, ∏ i, (2:ℝ)^(-r (f i)) := by
        simpa only [prod_const,card_univ,Fintype.card_fin,x] using
          (Fintype.prod_sum (fun (_ : Fin n) j => (2:ℝ)^(-r j)))
      _ = ∑ f, W f := by
        simp only [W,← Real.rpow_sum_of_pos (by norm_num : 0 < (2:ℝ)),sum_neg_distrib]
      _ ≤ ∑ _ : J → Fin (n+1), (1:ℝ) :=
        (Fintype.sum_fiberwise wordType W).symm.trans_le (sum_le_sum fun i _ => small i)
      _ ≤ _ := by simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using
        (bits_le_iff (J → Fin (n+1)) _).mp poly
  apply upper.not_gt
  calc
    _ < (2:ℝ)^(Real.logb 2 x * n) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (mul_lt_mul_of_pos_right (half_lt_self lg)
        (Nat.cast_pos.mpr hn))
    _ = _ := by rw [Real.rpow_mul_natCast (by norm_num),
                    Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans pos)]

lemma entropy (r w : J → ℝ) (hw : ∀ j, 0 < w j) (mass : ∑ j, w j = 1)
    (bound : ∑ j, (2:ℝ)^(-r j) ≤ 1) :
    -(∑ j, w j * Real.logb 2 (w j)) ≤ ∑ j, w j * r j := by
  have step (j : J) :
      (-(w j * Real.logb 2 (w j)) - w j * r j) * Real.log 2 ≤ (2:ℝ)^(-r j) - w j := by
    have h := hw j
    have b := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)^(-r j) / w j by positivity)
    rw [Real.log_div (by positivity) h.ne',Real.log_rpow (by norm_num)] at b
    have z := mul_le_mul_of_nonneg_left b h.le
    rw [mul_sub (w j) (_ / _) 1,mul_div_cancel₀ _ h.ne',mul_one] at z
    rw [Real.logb]
    have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc
      _ = w j * (-r j * Real.log 2 - Real.log (w j)) := by field_simp; ring
      _ ≤ _ := z
  have h := sum_le_sum (s:=univ) (fun j _ => step j)
  rw [← sum_mul,sum_sub_distrib,sum_sub_distrib,sum_neg_distrib,mass] at h
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_left (h.trans (sub_nonpos.mpr bound)) l)


theorem word_entropy (r w : J → ℝ) (W h : ℝ) (hw : ∀ j, 0 < w j)
    (mass : ∑ j, w j = 1) (hn : 0 ≤ W)
    (bound : ∀ {n : ℕ} (f : Fin n → J),
      (∑ i, r (f i)) + W * bits {g // wordType g = wordType f} ≤ n*h) :
    W * (-(∑ j, w j * Real.logb 2 (w j))) + ∑ j, w j * r j ≤ h := by
  rcases hn.eq_or_lt with e | pos
  · rw [← e,zero_mul,zero_add]
    have le (j : J) : r j ≤ h := by
      simpa only [e.symm,zero_mul,add_zero,sum_const,card_univ,Fintype.card_fin,
        one_smul,Nat.cast_one,one_mul] using bound (fun _ : Fin 1 => j)
    calc
      _ ≤ ∑ j, w j * h := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i) (hw i).le
      _ = h := by rw [← sum_mul,mass,one_mul]
  let l (j) := (h-r j)/W
  have lengths {n : ℕ} (f : Fin n → J) :
      bits {g // wordType g = wordType f} ≤ ∑ i, l (f i) := by
    simp only [l,← sum_div,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [le_div_iff₀ pos]
    linarith only [bound f]
  have lower := mul_le_mul_of_nonneg_left (entropy l w hw mass (kraft l lengths)) pos.le
  have equal : W * ∑ j, w j * l j = h - ∑ j, w j * r j := by
    calc
      _ = ∑ j, (w j*h-w j*r j) := by
        rw [mul_sum]
        refine sum_congr rfl (fun j _ => ?_)
        unfold l
        field_simp
      _ = _ := by rw [sum_sub_distrib,← sum_mul,mass,one_mul]
  exact le_sub_iff_add_le.mp (lower.trans_eq equal)

end AtgCheck.Readable
