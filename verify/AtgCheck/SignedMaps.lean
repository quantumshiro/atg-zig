import AtgCheck.Sparse

/-! A bounded dyadic restriction expands into signed restrictions, using
only (2H+1)^(number of sites) choices of digit planes per copy. -/
noncomputable section
namespace AtgCheck.Paper
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter
open scoped Classical
variable {S X Y : Type} {M : Layout S Y} {L : Layout S X} {H k : ℕ}

abbrev Planes (S : Type) (H : ℕ) := S → Fin (H+H+1)

lemma digit_system (H : ℕ) :
    ∃ d : ℚ → Fin (H+H+1) → ℚ, (∀ x i, Coeff 0 (d x i)) ∧
      ∀ x, Height H x → x = ∑ i, 2^((i.val:ℤ)-H) * d x i := by
  choose f hf using fun x : {x : ℚ // Height H x} => Stamp.exists_digits x.property
  let d (x : ℚ) (i : Fin (H+H+1)) : ℚ := if h : Height H x then (f ⟨x,h⟩ i : ℚ) else 0
  refine ⟨d,fun x i => ?_,fun x hx => ?_⟩
  · unfold d
    split
    · exact Coeff.sign _
    · exact Coeff.zero
  simp only [d, dif_pos hx, zpow_sub₀ (by norm_num : (2:ℚ) ≠ 0), zpow_natCast]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, hf ⟨x,hx⟩]
  exact (mul_div_cancel_left₀ x (by positivity : (2:ℚ)^H ≠ 0)).symm

variable [Fintype S] [Fintype Y]
lemma Maps.digitize {a : Maps M L} (ha : a.Bounded H) (v : Y → ℚ) :
    ∃ b : Planes S H → Maps M L, (∀ j, (b j).Signed) ∧
      ∀ x, a.run v x = ∑ j, 2^(∑ s, (((j s).val:ℤ) - H)) * (b j).run v x := by
  obtain ⟨d,hd,eq⟩ := digit_system H
  let b : Planes S H → Maps M L := fun j => {
    entry := fun s y x => d (a.entry s y x) (j s)
    site := fun s y y' x x' hy hx => by rw [a.site s y y' x x' hy hx] }
  refine ⟨b,fun _ _ _ _ => hd _ _,fun x => ?_⟩
  unfold run
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  have e (s : S) := eq _ (ha s y x)
  rw [Finset.prod_congr rfl (fun s _ => e s), Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib, Sparse.prod_two, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

lemma Stage.signed {b : ℝ} {v : Y → ℚ} {u : X → ℚ} (stage : Stage L u M v k H b) :
    ∃ (I : Type) (_ : Fintype I), (Fintype.card I:ℝ) ≤ 2^b * (Fintype.card (Planes S H) : ℝ) ∧
      ∃ (w : I → Maps M L) (z : I → ℤ), (∀ i, (w i).Signed) ∧
        ∀ x, Near k (u x) (∑ i, 2^z i * (w i).run v x) := by
  obtain ⟨J,_,card,a,ha,near⟩ := stage
  choose f hf e using fun j => Maps.digitize (ha j) v
  refine ⟨J × Planes S H,inferInstance,?_,fun i => f i.1 i.2,
    fun i => ∑ s, (((i.2 s).val:ℤ) - H),fun i => hf i.1 i.2,fun x => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right card (by positivity)
  · rw [Fintype.sum_prod_type]
    simpa only [e] using near x

lemma planes_cost (H : ℕ) (S : Type) [Fintype S] {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (Fintype.card (Planes S (H*n)):ℝ) ≤ 2^(ε*n) := by
  filter_upwards [poly_cost (2*Fintype.card S) he, eventually_ge_atTop (2*H)] with n b hn
  refine le_trans ?_ b
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  have : H*n+H*n+1 ≤ (n+1)^2 := by nlinarith
  exact_mod_cast this

end AtgCheck.Paper
