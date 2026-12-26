import AtgCheck.HighPrice

/-! A bad family at arbitrarily high precision gives a recurring integer
profile. Its target would be too expensive at the selected Euclidean price,
contradicting the two-mode lifting theorem. -/
noncomputable section
namespace AtgCheck.High
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter
open scoped Classical Pointwise

variable {E K : Type} {s : Finset E} {n : ℕ}

abbrev Profile (s : Finset E) := (Parts s → ℕ) × (Parts s → ℕ) × ℕ

def Sample (K : Type) [RCLike K] (m : Mode) (a d : Parts s → ℕ) (k q : ℕ) : Prop :=
  ∃ n ≥ q, ∃ h : ℕ, precisionCost m h ≤ (k : ℝ) * n ∧
    ∃ y : (Fin n → Letters a) → K,
      Near m (q*n) h (tpow (fun i => (target a ℤ i : K)) n) y ∧
        ∀ p : Price K s, p.width id = 1 → p.ρ (tensorObj ((layout a).pow n) y) ≤
          p.ρ (tensorObj (tagged d) (fun i => (stock d i : K))) ^ n

lemma sample_price [RCLike K] {m : Mode} (hm : Valid m) [Nontrivial s]
    {a d : Parts s → ℕ} {k : ℕ}
    (freq : ∃ᶠ q in atTop, Sample K m a d k q) (p : Price ℚ s) :
    p (tensorObj (layout a) (fun i => (target a ℤ i : ℚ))) ≤
      p (tensorObj (tagged d) (fun i => (stock d i : ℚ))) + k * p.width id := by
  let := Lift.lifting
  refine (Lifting.lift K s _ _ (layout a) (tagged d) (target a ℤ) (stock d)
    (target_ne _) (stock_unit _) m hm k ?_).2.2 p
  intro q ε he n₀
  obtain ⟨r,hr,n,hn,h,hc,y,near,all⟩ := frequently_atTop.mp freq (max q n₀)
  obtain ⟨hq,h₀⟩ := max_le_iff.mp hr
  exact ⟨n,h₀.trans hn,h,hc.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right he.le) (by positivity)), y,
      near.weaken hm (Nat.mul_le_mul_right _ hq) le_rfl,all⟩

def blocks {b : Bundle E} (hb : b.On s) (n : ℕ) (i : Parts s) := ⌊payload hb i / n⌋₊

lemma blocks_le {b : Bundle E} (hb : b.On s) (hn : 0 < n) (i : Parts s) :
    (n : ℝ) * blocks hb n i ≤ payload hb i :=
  (le_div_iff₀' (Nat.cast_pos.mpr hn)).mp
    (Nat.floor_le (div_nonneg (bits_nonneg _) (by positivity)))

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Expensive (a d : Parts s → ℕ) (k : ℕ) : Prop :=
  gauge s (tensorObj (tagged d) (fun i => (stock d i : ℚ))) +
    k * (gauge s).width id < gauge s (tensorObj (layout a) (fun i => (target a ℤ i : ℚ)))

lemma finite_profiles (K : Type) [RCLike K] {m : Mode} (hm : Valid m)
    [Nontrivial s] (top : Profile s) :
    ¬ ∀ q : ℕ, ∃ r : Profile s, r ≤ top ∧ Expensive r.1 r.2.1 r.2.2 ∧
      Sample K m r.1 r.2.1 r.2.2 q := by
  intro seq
  let I := Set.Iic top
  let : Finite I := Set.finite_Iic top
  have hh : ∃ᶠ q in atTop, ∃ r : I, Expensive r.val.1 r.val.2.1 r.val.2.2 ∧
      Sample K m r.val.1 r.val.2.1 r.val.2.2 q := by
    refine Frequently.of_forall fun q => ?_
    obtain ⟨r,le,h⟩ := seq q
    exact ⟨⟨r,le⟩,h⟩
  obtain ⟨r,hr⟩ := frequently_exists.mp hh
  exact (hr.exists.choose_spec.1).not_ge (sample_price hm (hr.mono fun _ h => h.2) (gauge s))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def overhead (s : Finset E) := (∑ i : Parts s, W i.val) + W s * (2 + bits (Parts s))

lemma blocks_cost {b : Bundle E} (hb : b.On s) (n : ℕ) :
    b.charge W / n ≤ gauge s
      (tensorObj (layout (blocks hb n)) (fun i => (target (blocks hb n) ℤ i : ℚ))) +
        ∑ i : Parts s, W i.val := by
  rw [target_price,← sum_kind hb, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [gauge_parts,mul_div_assoc]
  simpa only [blocks,mul_add,mul_one] using mul_le_mul_of_nonneg_left
    (Nat.lt_floor_add_one (payload hb i / n)).le (W_nonneg i.val)


def limit (s : Finset E) (B : ℝ) : Profile s :=
  (fun _ => ⌈B⌉₊, rounded s (W s * B), ⌈B⌉₊)

lemma limits {b : Bundle E} (hb : b.On s) {c z B : ℝ} (hc : 0 ≤ c) (hz : 0 ≤ z)
    (gap : c + W s * z < b.charge W) (hn : 0 < n) (hB : b.load / n ≤ B) :
    (blocks hb n, rounded s (c/n), ⌈z / n⌉₊) ≤ limit s B := by
  have w := W_nonneg s
  have le := gap.trans_le (charge_le _ hb)
  have wp : 0 < W s := w.lt_of_ne fun e => by rw [← e] at le; linarith
  have co : c / n ≤ W s * B := calc
    _ ≤ W s * b.load / n := div_le_div_of_nonneg_right
      (le_trans (le_add_of_nonneg_right (mul_nonneg w hz)) le.le) (by positivity)
    _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hB w
  have zo : z < b.load := (mul_lt_mul_iff_right₀ wp).mp ((le_add_of_nonneg_left hc).trans_lt le)
  refine ⟨fun i => (Nat.floor_mono ((div_le_div_of_nonneg_right
    (payload_le hb i) (Nat.cast_nonneg n)).trans hB)).trans (Nat.floor_le_ceil B),
      fun i => Nat.ceil_mono (div_le_div_of_nonneg_right co (W_nonneg i.val)),
        Nat.ceil_mono ((div_le_div_of_nonneg_right zo.le (by positivity)).trans hB)⟩

lemma gap_survives [Nonempty s] {b : Bundle E} (hb : b.On s) {c z : ℝ}
    (hc : 0 ≤ c) (hz : 0 ≤ z) (n : ℕ)
    (gap : (c + W s * z) / n + overhead s < b.charge W / n) :
    Expensive (blocks hb n) (rounded s (c/n)) ⌈z / n⌉₊ := by
  have le := gap.trans_le (blocks_cost hb n)
  rw [add_div,mul_div_assoc,overhead] at le
  have ceil := mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (div_nonneg hz (Nat.cast_nonneg n))).le (W_nonneg s)
  unfold Expensive
  rw [gauge_value]
  refine lt_of_le_of_lt (add_le_add (supply_le (s := s)
    (div_nonneg hc (Nat.cast_nonneg n))) ceil) ?_
  linarith

end AtgCheck.High
