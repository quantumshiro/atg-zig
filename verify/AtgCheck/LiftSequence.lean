import AtgCheck.Lift

/-! The two statements of Lemma 6.2 in limit notation. The limsup
is taken in the extended reals to include unbounded denominators. -/
noncomputable section
namespace AtgCheck.Lift
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open Filter Paper
open scoped Classical Pointwise

variable {ι S X Y : Type} {f : Filter ι} [f.NeBot]
  [Fintype X] [Fintype Y] [Fintype S] [Nontrivial S]
  {L : Layout S X} {M : Layout S Y} {T : X → ℚ} {V : Y → ℚ}
  {n h : ι → ℕ} {rate : ι → ℝ} {D k : ℕ}

theorem absolute_limit {F : Type} [RCLike F]
    (ht : ∀ x, Whole (T x)) (hv : ∀ y, Whole (V y)) (ne : V ≠ 0)
    (powers : Tendsto n f atTop) (growth : Tendsto rate f atTop)
    (a : ∀ᶠ i in f, ∃ U : (Fin (n i) → X) → F, Domination L M V U ∧
      ∀ x, ‖(↑(tpow T (n i) x : ℚ) : F) - U x‖ ≤ (2:ℝ)^(-(rate i*n i))) :
    BelowMod (Raw.of L T).obj (Raw.of M V).obj := by
  apply small_error (F := F) ht hv ne
  intro R
  apply powers.frequently
  apply Eventually.frequently
  filter_upwards [growth.eventually_ge_atTop (R:ℝ),a] with i hi ha
  obtain ⟨u,gap,close⟩ := ha
  refine ⟨u,gap,fun x => (close x).trans ?_⟩
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_natCast, Nat.cast_mul]
  exact inv_anti₀ (by positivity)
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hi (by positivity)))

def penalty (h n : ℕ) : EReal := ↑(Real.logb 2 ((h:ℝ)+2) / (n:ℝ))

theorem divisible_limit {F : Type} [Field F] [CharZero F]
    (hd : 2 ≤ D) (ht : ∀ x, Whole (T x)) (hv : ∀ y, Whole (V y)) (ne : V ≠ 0)
    (powers : Tendsto n f atTop) (growth : Tendsto rate f atTop)
    (denominator : limsup (fun i => penalty (h i) (n i)) f ≤ ↑(k:ℝ))
    (a : ∀ᶠ i in f, ∃ U P N : (Fin (n i) → X) → ℚ,
      Domination L M V (fun x => (U x : F)) ∧
      (∀ x, tpow T (n i) x = P x + (U x + N x)) ∧
      (∀ x, Divides D ⌈rate i*n i⌉₊ (P x)) ∧
      (∀ x, Clears D (h i) (N x)) ∧
      ∀ x, |(N x : ℝ)| ≤ (D:ℝ)^(-(rate i*n i))) :
    BelowMod (Raw.of L T).obj ((Raw.of M V).obj * coin ℚ S ^ k) := by
  apply two_errors (F := F) hd ht hv ne
  intro R ε he
  have low := eventually_lt_of_limsup_lt (denominator.trans_lt
    (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ he)))
  apply powers.frequently
  apply Eventually.frequently
  filter_upwards [powers.eventually (eventually_gt_atTop 0),growth.eventually_ge_atTop (R:ℝ),
    low,a] with i hn hi budget ha
  obtain ⟨u,p,z,gap,eq,pay,clear,close⟩ := ha
  have le : (↑(R*n i : ℕ) : ℝ) ≤ rate i*n i := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hi (by positivity)
  refine ⟨h i,u,p,z,gap,?_,eq,fun x => (pay x).mono ?_,clear,fun x => ?_⟩
  · exact ((div_lt_iff₀ (by positivity : 0 < (n i:ℝ))).mp (EReal.coe_lt_coe_iff.mp budget)).le
  · exact_mod_cast le.trans (Nat.le_ceil _)
  have pos : 1 ≤ (D:ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hD : 0 < (D:ℝ) := zero_lt_one.trans_le pos
  have e := close x
  rw [Real.rpow_neg hD.le] at e
  have g := e.trans (inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le pos le))
  rw [Real.rpow_natCast,← one_div,le_div_iff₀ (by positivity)] at g
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_one,Rat.cast_abs,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,abs_mul,
    abs_of_pos (pow_pos hD _),mul_comm]
  exact g

end AtgCheck.Lift
