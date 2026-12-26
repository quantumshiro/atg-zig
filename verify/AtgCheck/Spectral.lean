import AtgCheck.SpatialLaws
import OAI.NumberTheory.Transcendence.TensorRate.PriceImage
import OAI.NumberTheory.Transcendence.TensorRate.Compactness

/-! Proposition 3.1. A uniform spectral gap buys a bit. After passing
through an extension field, the bit pays for the descent to tensor
classes. A fixed diagonal catalyst can be reused at every block. -/
noncomputable section
namespace AtgCheck.Ordinary
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorClass Filter
open scoped Classical Pointwise
variable {K S : Type} [Field K]

lemma products {x y a b : TensorClass K S} (h : x ≤ y) (g : a ≤ b) :
    x * a ≤ y * b := by
  obtain ⟨x,rfl⟩ := tensorClass_onto x
  obtain ⟨y,rfl⟩ := tensorClass_onto y
  obtain ⟨a,rfl⟩ := tensorClass_onto a
  obtain ⟨b,rfl⟩ := tensorClass_onto b
  exact tensorClass_le.mpr ((tensorClass_le.mp h).mul (tensorClass_le.mp g))

lemma powers {x y : TensorClass K S} (n : ℕ) (h : x ≤ y) : x^n ≤ y^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact products ih h

section
variable [Finite S] [Nonempty S]

lemma reuse {x y : TensorClass K S} (hy : 1 ≤ y) {c m : ℕ} (hc : 0 < c) (hm : 0 < m)
    (step : c * x^m ≤ c * y^m) : ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, x^n ≤ C * y^n := by
  obtain ⟨r,hr⟩ := exists_nat_bound x
  let R := r + 1
  let C := c * R ^ m
  have hR : 0 < R := Nat.succ_pos _
  have hC : 0 < C := Nat.mul_pos hc (pow_pos hR m)
  have hx : x ≤ R := tensorClass_le_card _ _ (Nat.le_succ r) hr
  have block : C * x^m ≤ C * y^m := by
    unfold C
    rw [Nat.cast_mul,mul_comm (c : TensorClass K S),mul_assoc,mul_assoc]
    exact products (le_refl _) step
  refine ⟨C,hC,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n < m
    · have lim : R ^ n ≤ C := (Nat.pow_le_pow_right hR e.le).trans
        (Nat.le_mul_of_pos_left _ hc)
      have h' : x^n ≤ (↑(R^n) : TensorClass K S) := by
        rw [Nat.cast_pow]
        exact powers n hx
      have low : 1 ≤ y^n := by simpa using powers n hy
      exact (tensorClass_le_card _ _ lim h').trans (by
        simpa only [mul_one] using products (le_refl (C : TensorClass K S)) low)
    · have h' := ih (n-m) (by omega)
      calc
        x^n = x^(n-m) * x^m := by rw [← pow_add,Nat.sub_add_cancel (by omega : m ≤ n)]
        _ ≤ (C * y^(n-m)) * x^m := products h' le_rfl
        _ = (C * x^m) * y^(n-m) := mul_right_comm _ _ _
        _ ≤ (C * y^m) * y^(n-m) := products block le_rfl
        _ = C * y^n := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : m ≤ n)]

end

variable [Finite S] [Nontrivial S]

lemma gap {x y : Obj K S} (hx : x ≠ 0) (hy : y ≠ 0) (h : ∀ φ : Point K S, φ x < φ y) :
    ∃ m : ℕ, 0 < m ∧ ∀ φ : Point K S, φ (coin K S * x ^ m) ≤ φ (y ^ m) := by
  obtain ⟨q,_⟩ := MenuPoint.exists_modular K S
  have cont : Continuous (fun φ : Point K S => φ x / φ y) :=
    (Point.continuous_eval x).div (Point.continuous_eval y) (fun φ => (φ.pos hy).ne')
  obtain ⟨p,_,top⟩ := isCompact_univ.exists_isMaxOn ⟨q,Set.mem_univ _⟩ cont.continuousOn
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/2)
    ((div_lt_one (p.pos hy)).mpr (h p))
  have pos : 0 < m := Nat.pos_of_ne_zero (by intro e; rw [e,pow_zero] at hm; norm_num at hm)
  refine ⟨m,pos,fun φ => ?_⟩
  have le : φ x / φ y ≤ p x / p y := top (Set.mem_univ φ)
  have half := (pow_le_pow_left₀ (div_nonneg (φ.pos hx).le (φ.pos hy).le) le m).trans hm.le
  rw [div_pow,div_le_div_iff₀ (pow_pos (φ.pos hy) _) (by norm_num),one_mul,mul_comm] at half
  rwa [φ.mul,φ.bit,φ.pow,φ.pow]

theorem strict (x y : Obj K S) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ φ : Point K S, φ x < φ y) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, ((Raw.label K id (Fin C)).obj * y^n).Res (x^n) := by
  obtain ⟨m,hm,t⟩ := gap hx hy h
  obtain ⟨F,_,σ,nf,_⟩ := exists_big K
  have tx := Full.exchange (base_ne σ (mul_ne_zero coin_ne (pow_ne_zero m hx)))
    (base_ne σ (pow_ne_zero m hy)) (fun p hp => t (Point.base σ ⟨_,Full.isPoint p hp⟩))
  obtain ⟨n,hn,w,b,le⟩ := ((eventually_gt_atTop 0).and
    (PowerComparison.powers σ nf (pow_ne_zero m hy) tx 1 one_pos)).exists
  rw [Real.rpow_one] at b
  have hw : w ≤ 2^n := by exact_mod_cast b
  have a : (w : TensorClass K S) ≤ ↑(2^n : ℕ) := tensorClass_le_card _ _ hw le_rfl
  have v := le.trans (products a le_rfl)
  rw [tensorClass_mul,coin,diag_fin,mul_pow,tensorClass_pow,tensorClass_pow,← pow_mul,← pow_mul,
    ← Nat.cast_pow] at v
  obtain ⟨C,hC,g⟩ := reuse (TensorClass.one_le hy) (pow_pos (by norm_num) n) (Nat.mul_pos hm hn) v
  refine ⟨C,hC,fun i => tensorClass_le.mp ?_⟩
  rw [tensorClass_mul,diag_fin,tensorClass_pow,tensorClass_pow]
  exact g i

theorem spectral : Spectral where
  compact _ _ := inferInstance
  strict := strict
  extension := Full.extension

end AtgCheck.Ordinary
