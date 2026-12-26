import AtgCheck.LiftBudget

/-! Lemma 6.2. The hypotheses are cofinal: every fixed accuracy and
every positive slack in the denominator rate occur at arbitrarily
large powers. The conclusion uses OpenAI's full modular preorder. -/
noncomputable section
namespace AtgCheck.Lift
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open Filter Paper
open scoped Classical Pointwise

variable {S X Y : Type} [Fintype X] [Fintype Y] [Fintype S] [Nontrivial S]
  {L : Layout S X} {M : Layout S Y} {T : X → ℚ} {V : Y → ℚ}
  {n l k D h p r : ℕ}

lemma denominator_rate (hl : 0 < l) (hn : 8*l ≤ n)
    (rate : Real.logb 2 ((h:ℝ)+2) ≤ (k + 1/(8*l:ℝ))*n) :
    h+2 ≤ 2^(k*n+n/(4*l)) := by
  have small : n < (n/(4*l)+1)*(4*l) :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0 < 4*l)).mp (Nat.lt_succ_self _)
  have pos : 1 ≤ n/(4*l) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
  have le : n ≤ n/(4*l) * (8*l) := by nlinarith
  have a : 1/(8*l:ℝ)*n ≤ (↑(n/(4*l) : ℕ) : ℝ) := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
    exact_mod_cast le
  have b := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by positivity)).mp rate
  have z : (h:ℝ)+2 ≤ 2^((↑(k*n+n/(4*l) : ℕ)) : ℝ) :=
    b.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      rw [add_mul,Nat.cast_add,Nat.cast_mul]
      exact add_le_add le_rfl a))
  rw [Real.rpow_natCast] at z
  exact_mod_cast z

omit [Fintype S] [Nontrivial S] [Fintype Y] in
lemma integral_bound (ht : ∀ x, Whole (T x)) : ∃ r : ℕ, ∀ x, Coeff r (T x) := by
  choose z eq using ht
  let r := ∑ x, (z x).natAbs
  refine ⟨r,fun x => ⟨⟨z x,eq x⟩,?_⟩⟩
  have le : (z x).natAbs ≤ r := Finset.single_le_sum (f := fun x => (z x).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
  have e : ((z x).natAbs : ℚ) ≤ 2^r := by exact_mod_cast le.trans Nat.lt_two_pow_self.le
  rw [eq]
  simpa using e

omit [Fintype S] [Nontrivial S] in
lemma base (ht : ∀ x, Whole (T x)) (hv : ∀ y, Whole (V y)) :
    ∃ p r : ℕ, Fintype.card X ≤ 2^(p+r) ∧ (∀ x, Coeff (p+r) (T x)) ∧
      Fintype.card Y ≤ 2^p ∧ (∀ y, Coeff r (V y)) := by
  obtain ⟨a,ha⟩ := integral_bound ht
  obtain ⟨b,hb⟩ := integral_bound hv
  refine ⟨Fintype.card X + Fintype.card Y,a+b,?_,
    fun x => (ha x).mono (by omega),?_,fun y => (hb y).mono (by omega)⟩
  · exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))

def Domination {F : Type} [Field F] [CharZero F] (L : Layout S X) (M : Layout S Y)
    (V : Y → ℚ) (U : (Fin n → X) → F) : Prop :=
  ∀ φ : Point F S, φ (Raw.of (L.pow n) U).obj ≤ φ (Raw.of M (fun y => (V y : F))).obj ^ n

lemma realize {F : Type} [Field F] [CharZero F] {U : (Fin n → X) → F}
    (gap : Domination L M V U) (hv : V ≠ 0) (hy : Fintype.card Y ≤ 2^p) (hb : ∀ y, Coeff r (V y)) :
    ∃ C a, Nonempty (Family (L.pow n) U ((Raw.of M V).obj^n) ((p+r)*n) C a) := by
  let w (y : Y) := (V y : F)
  have ne : (Raw.of M w).obj ≠ 0 := Raw.obj_ne.mpr (by
    intro e
    exact hv (funext fun y => (Rat.cast_eq_zero (α := F)).mp (congrFun e y)))
  have id : (Raw.of (M.pow n) (fun y => (↑(tpow V n y : ℚ) : F))).obj =
      (Raw.of M w).obj^n := by
    have e : (fun y => (↑(tpow V n y : ℚ) : F)) = tpow w n := by
      funext y
      simp [w,tpow,tpi]
    rw [e,← Raw.power_obj]
  rw [← Raw.power_obj,add_mul]
  apply family (M := M.pow n) (power_card hy n) (power_coeff hb n)
  · rw [id]
    exact pow_ne_zero n ne
  intro φ
  rw [id,φ.pow]
  exact gap φ

def Small (F : Type) [RCLike F] (L : Layout S X) (T : X → ℚ) (M : Layout S Y)
    (V : Y → ℚ) (R n : ℕ) : Prop :=
  ∃ U : (Fin n → X) → F, Domination L M V U ∧
    ∀ x, ‖(↑(tpow T n x : ℚ) : F) - U x‖ ≤ ((2:ℝ)^(R*n))⁻¹

def Two (F : Type) [Field F] [CharZero F] (L : Layout S X) (T : X → ℚ) (M : Layout S Y)
    (V : Y → ℚ) (D k R : ℕ) (ε : ℝ) (n : ℕ) : Prop :=
  ∃ (h : ℕ) (U P N : (Fin n → X) → ℚ),
    Domination L M V (fun x => (U x : F)) ∧ Real.logb 2 ((h:ℝ)+2) ≤ (k+ε)*n ∧
    (∀ x, tpow T n x = P x + (U x + N x)) ∧ (∀ x, Divides D (R*n) (P x)) ∧
    (∀ x, Clears D h (N x)) ∧ ∀ x, |(D:ℚ)^(R*n) * N x| ≤ 1


omit [Fintype X] [Fintype Y] [Fintype S] [Nontrivial S] in
lemma reindex {B : Type} {i j : Fintype B} (w : B → ℚ)
    (h : ∑ x ∈ @Finset.univ B i, w x = 0) :
    ∑ x ∈ @Finset.univ B j, w x = 0 := by
  rwa [Subsingleton.elim j i]

/-- Lemma 6.2 for a real or complex approximant at arbitrarily high
absolute precision. Only nonvanishing of the supply is needed. -/
theorem small_error {F : Type} [RCLike F] (ht : ∀ x, Whole (T x)) (hv : ∀ y, Whole (V y))
    (ne : V ≠ 0) (seq : ∀ R, ∃ᶠ n : ℕ in atTop, Small F L T M V R n) :
    BelowMod (Raw.of L T).obj (Raw.of M V).obj := by
  obtain ⟨p,r,hx,bound,hy,bv⟩ := base ht hv
  have tests : Available L T (Raw.of M V).obj (p+r) 0 := by
    intro R l hl
    obtain ⟨n,⟨U,gap,error⟩,hn⟩ :=
      ((seq (accuracy (p+r) R l)).and_eventually (eventually_ge_atTop (8*l))).exists
    obtain ⟨C,a,⟨A⟩⟩ := realize gap ne hy bv
    refine ample (Raw.obj_ne.mpr ne) hx hn hl (h := 0) ?_ A ?_
    · have e : 1 ≤ n/(4*l) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
      exact (show 0+2 = 2^1 by decide).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    intro b f hf kill
    apply reindex (i := @Pi.instFintype (Fin b) (fun _ => Fin n → X) (fun _ _ => Classical.propDecidable _) _ _)
    refine absolute (A := A) (f := f) (power_card hx n) (power_coeff bound n)
      (N := fun x => (↑(tpow T n x : ℚ) : F) - U x) (fun _ => by ring) error ?_ hf kill
    intro m hm
    rw [Fintype.card_fin]
    exact fast _ _ (by omega) hl b m hm
  simpa only [pow_zero,mul_one] using tests.modular (Raw.obj_ne.mpr ne) hx bound bv

/-- Lemma 6.2 with both errors. A coefficient of P may have arbitrary
magnitude. This argument works for any integer radix at least two. -/
theorem two_errors {F : Type} [Field F] [CharZero F] (hd : 2 ≤ D)
    (ht : ∀ x, Whole (T x)) (hv : ∀ y, Whole (V y)) (ne : V ≠ 0)
    (seq : ∀ R, ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, Two F L T M V D k R ε n) :
    BelowMod (Raw.of L T).obj ((Raw.of M V).obj * coin ℚ S ^ k) := by
  obtain ⟨p,r,hx,bound,hy,bv⟩ := base ht hv
  refine Available.modular (Raw.obj_ne.mpr ne) hx bound bv ?_
  intro R l hl
  obtain ⟨n,⟨h,U,P,N,gap,rate,eq,hp,clear,small⟩,hn⟩ :=
    ((seq (accuracy (p+r) R l) (1/(8*l)) (by positivity)).and_eventually
      (eventually_ge_atTop (8*l))).exists
  obtain ⟨C,a,⟨A⟩⟩ := realize gap ne hy bv
  refine ample (Raw.obj_ne.mpr ne) hx hn hl (denominator_rate hl hn rate) A ?_
  intro b f hf kill
  apply reindex (i := @Pi.instFintype (Fin b) (fun _ => Fin n → X) (fun _ _ => Classical.propDecidable _) _ _)
  refine divisible (A := A) (f := f) hd (power_card hx n) (power_coeff bound n) eq hp clear small ?_ hf kill
  intro m hm
  rw [Fintype.card_fin]
  exact lt_of_le_of_lt (Nat.add_le_add_right (by omega : b ≤ 2*b) _)
    (fast _ _ (by omega) hl b m hm)

end AtgCheck.Lift
