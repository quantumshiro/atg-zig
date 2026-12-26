import AtgCheck.HighSupply

/-! Round the supply for each possible terminal set independently. The price
is controlled in both directions, including at non-Euclidean test prices. -/
noncomputable section
namespace AtgCheck.High
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter
open scoped Classical Pointwise

variable {E K : Type} {s : Finset E} {n : ℕ}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def gauge (s : Finset E) := (selectPrice E).pull (Subtype.val : s → E)

lemma gauge_value (s : Finset E) : (gauge s).width id = W s := by
  rw [gauge,Price.width_pull,selected_width]
  simp

lemma gauge_parts (i : Parts s) : (gauge s).width (place i) = W i.val := by
  rw [gauge,Price.width_pull]
  change (selectPrice E).width (Subtype.val : i.val → E) = _
  rw [selected_width]
  simp

def rounded (s : Finset E) (c : ℝ) (i : Parts s) := ⌈c / W i.val⌉₊

lemma rounded_le {c : ℝ} (hc : 0 ≤ c) (i : Parts s) :
    W i.val * rounded s c i ≤ c + W s := by
  have h := W_nonneg i.val
  refine (mul_le_mul_of_nonneg_left
    (Nat.ceil_lt_add_one (div_nonneg hc h)).le h).trans ?_
  rw [mul_add,mul_one]
  refine add_le_add ?_ (W_mono (Finset.mem_powerset.mp i.prop))
  rcases h.eq_or_lt with hz | hp
  · simpa [← hz]
  rw [mul_div_cancel₀ _ hp.ne']

variable [Nonempty s]

lemma supply_le {c : ℝ} (hc : 0 ≤ c) :
    let d := rounded s c
    gauge s (tensorObj (tagged d) (fun i => (stock d i : ℚ))) ≤
      c + W s + W s * bits (Parts s) := by
  have h := stock_upper (rounded s c) (gauge s) (c := c + W s) (fun i => by
    rw [gauge_parts]
    exact rounded_le hc i)
  rwa [gauge_value] at h

variable [Field K]

lemma supply_ge (p : Price K s) (q : Price K E)
    (pull : q.pull Subtype.val = p) (unit : p.width id = 1) (c : ℝ) :
    let d := rounded s c
    distortion W s q * c ≤ p (tensorObj (tagged d) (fun i => (stock d i : K))) := by
  have hu : wid q s = 1 := by rw [← pull,Price.width_pull] at unit; exact unit
  obtain ⟨_,_,u,hus,hu2,hit⟩ := distortion_test hu
  have pos := two_W_pos hu2
  let i : Parts s := ⟨u,Finset.mem_powerset.mpr hus⟩
  have h := p.res (stock_lower (rounded s c) i)
  rw [Price.label,letter_bits,← pull,Price.width_pull] at h
  rw [← pull, hit]
  refine le_trans ?_ h
  change wid q u / W u * c ≤ wid q u * ↑⌈c / W u⌉₊
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (q.width_nonneg _)


lemma test_power [CharZero K] {c : ℝ} {x : Obj K E} {y : Obj K s}
    (hn : 0 < n) (cost : Cost W s x c)
    (res : x.Res (Obj.map Subtype.val y)) (p : Price K s) (unit : p.width id = 1) :
    let d := rounded s (c/n)
    p.ρ y ≤ p.ρ (tensorObj (tagged d) (fun i => (stock d i : K))) ^ n := by
  dsimp only
  rw [Price.ρ_of _ (stock_nonzero _)]
  by_cases z : y = 0
  · rw [z,p.ρ_zero]
    positivity
  rw [Price.ρ_of _ z,← Real.rpow_mul_natCast (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  obtain ⟨q,pull⟩ := pull_extend (i := (Subtype.val : s → E)) Subtype.val_injective p
  have hu : wid q s = 1 := by rw [← pull,Price.width_pull] at unit; exact unit
  have fit : Fits p y (distortion W s q * c) := by
    rw [← pull]
    exact fits_pull.mpr ((units.mp cost q hu).res res)
  refine (fit z).trans ((div_le_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n)).mp ?_)
  rw [mul_div_assoc]
  exact supply_ge p q pull unit _

section
variable {F : Type} [RCLike F]

lemma restricted {b : Bundle E} (hb : b.On s) {a : Parts s → ℕ}
    (bound : ∀ i, (n:ℝ)*a i ≤ payload hb i)
    {x : b.Index → F} {m : Mode} {q h : ℕ}
    (near : Near m q h (b.Y F) x) {c : ℝ} (cost : Cost W s (tensorObj b.layout x) c)
    (hn : 0 < n) :
    let d := rounded s (c/n)
    ∃ y : (Fin n → Letters a) → F,
      Near m q h (tpow (fun i => (target a ℤ i : F)) n) y ∧
        ∀ p : Price F s, p.width id = 1 → p.ρ (tensorObj ((layout a).pow n) y) ≤
          p.ρ (tensorObj (tagged d) (fun i => (stock d i : F))) ^ n := by
  obtain ⟨f,hf,eq⟩ := select_target (K := F) hb bound
  refine ⟨x ∘ f,fun i => ?_, test_power hn cost ?_⟩
  · rw [eq]
    exact near _
  rw [← Raw.map_obj]
  exact res_pull hf (fun _ => rfl)

end

end AtgCheck.High
