import AtgCheck.DirectCopies

/-! Lemma 5.4. Convert an arbitrary fixed even radix into dyadic maps.
Expand cleared numerators only. Short-vector transference rounds the
combination of signed restrictions all at once. -/
noncomputable section
namespace AtgCheck.Paper
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open Filter
open scoped Classical Pointwise
variable {S X Y : Type} {L : Layout S X} {M : Layout S Y}
  {D H k p q r d : ℕ} {u : X → ℚ} {v : Y → ℚ}

def RadixHeight (D H : ℕ) (x : ℚ) : Prop :=
  (∃ a : ℤ, D^H * x = a) ∧ |x| ≤ (D:ℚ)^H

def RadixNear (D k : ℕ) (x y : ℚ) : Prop :=
  ∃ a : ℤ, |x-y-D^k*a| ≤ ((D:ℚ)^k)⁻¹

lemma RadixNear.dyadic (hd : 2 ≤ D) (even : Even D) {x y : ℚ}
    (h : RadixNear D k x y) : Near k x y := by
  obtain ⟨a,e⟩ := h
  obtain ⟨b,hb⟩ := even
  have he : (D:ℚ) = 2*b := by exact_mod_cast (show D = 2*b by omega)
  refine ⟨(b:ℤ)^k*a,?_⟩
  rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← mul_assoc, ← mul_pow, ← he,
    zpow_neg,zpow_natCast]
  apply e.trans
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num)
    (by exact_mod_cast hd) _)

lemma RadixHeight.cleared (hd : D ≤ 2^p) {x : ℚ} (h : RadixHeight D H x) :
    Height (2*p*H) (D^H*x) := by
  have e : (D:ℚ)^H ≤ 2^(p*H) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hd) _
  have hc : Coeff (2*p*H) (D^H*x) := by
    refine ⟨h.1,?_⟩
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℚ) ≤ D^H),two_mul,add_mul,pow_add]
    exact mul_le_mul e (h.2.trans e) (abs_nonneg _) (by positivity)
  exact (Stamp.Lattice.pow_coeff _).mul hc

def Maps.times (a : Maps M L) (c : ℚ) : Maps M L where
  entry s y x := c * a.entry s y x
  site s y y' x x' hy hx := by rw [a.site s y y' x x' hy hx]

variable [Fintype S] [Fintype X] [Fintype Y]
omit [Fintype X] in
lemma Maps.run_times (a : Maps M L) (c : ℚ) (v : Y → ℚ) (x : X) :
    (a.times c).run v x = c^(Fintype.card S) * a.run v x := by
  simp only [run,times, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

def RadixStage (D : ℕ) (L : Layout S X) (u : X → ℚ) (M : Layout S Y)
    (v : Y → ℚ) (k H : ℕ) (b : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), (Fintype.card I:ℝ) ≤ 2^b ∧
    ∃ a : I → Maps M L, (∀ i s y x, RadixHeight D H ((a i).entry s y x)) ∧
      ∀ x, RadixNear D k (u x) (∑ i, (a i).run v x)

def RadixCompare (D : ℕ) (L : Layout S X) (u : X → ℚ) (M : Layout S Y) (v : Y → ℚ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ c : ℕ, 0 < c → ∃ H : ℕ, ∀ᶠ n : ℕ in atTop,
    RadixStage D (L.pow n) (tpow u n) (M.pow n) (tpow v n) (c*n) (H*n) (ε*n)

variable {b : ℝ}
omit [Fintype X] in
lemma RadixStage.signed (hD : 2 ≤ D) (even : Even D) (hd : D ≤ 2^p)
    (h : RadixStage D L u M v k H b) :
    ∃ (I : Type) (_ : Fintype I), (Fintype.card I:ℝ) ≤ 2^b * (Fintype.card (Planes S (2*p*H)):ℝ) ∧
      ∃ (w : I → Maps M L) (z : I → ℚ), (∀ i, (w i).Signed) ∧
        ∀ x, Near k (u x) (∑ i, z i * (w i).run v x) := by
  obtain ⟨J,_,card,a,ha,near⟩ := h
  let c : ℚ := ((D:ℚ)^H)^(Fintype.card S)
  let g (j : J) := (a j).times (D^H)
  have hb (j : J) : (g j).Bounded (2*p*H) := fun s y x => (ha j s y x).cleared hd
  choose f hf e using fun j => Maps.digitize (hb j) v
  refine ⟨J × Planes S (2*p*H),inferInstance,?_,fun i => f i.1 i.2,
    fun i => c⁻¹ * (2:ℚ)^(∑ s, (((i.2 s).val:ℤ) - (2*p*H:ℕ))),fun i => hf i.1 i.2,fun x => ?_⟩
  · rw [Fintype.card_prod,Nat.cast_mul]; gcongr
  · have hc : c ≠ 0 := by
      have : 0 < D := by omega
      unfold c
      positivity
    have id (j : J) : (a j).run v x = c⁻¹ * (g j).run v x := by
      rw [show (g j).run v x = c * (a j).run v x from Maps.run_times _ _ _ _,inv_mul_cancel_left₀ hc]
    rw [Fintype.sum_prod_type]
    have t := (near x).dyadic hD even
    simp_rw [id,e,Finset.mul_sum,← mul_assoc] at t
    exact t

variable [Nonempty S]

theorem RadixCompare.dyadic (hD : 2 ≤ D) (even : Even D)
    {s : ℕ} (hu : ∀ x, Coeff r (u x)) (hv : ∀ y, Coeff s (v y))
    (h : RadixCompare D L u M v) : Compare L u M v := by
  intro ε he c _
  let p := Nat.clog 2 (Fintype.card X)
  let q := Nat.clog 2 (Fintype.card Y)
  let R := Nat.clog 2 D
  let d := 3*p+(q+s)+1+c
  let K := 2*(p+(d+c))+r+1
  have hx : Fintype.card X ≤ 2^p := (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
  have hy : Fintype.card Y ≤ 2^q := (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
  have hd : D ≤ 2^R := (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
  obtain ⟨H,ev⟩ := h (ε/2) (half_pos he) K (Nat.succ_pos _)
  refine ⟨d,?_⟩
  filter_upwards [ev,planes_cost (2*R*H) S (half_pos he),eventually_ge_atTop 1]
    with n st cost hn
  obtain ⟨I,_,hi,w,z,hs,near⟩ := st.signed hD even hd
  have card : (Fintype.card I:ℝ) ≤ 2^(ε*n) := by
    rw [mul_assoc (2*R)] at cost
    rw [show ε*n = ε/2*n + ε/2*n by ring,Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    exact hi.trans (mul_le_mul_of_nonneg_left cost (by positivity))
  have hh : 3*(p*n) + (q*n+s*n) + 1 + c*n ≤ d*n := by
    unfold d
    simp only [add_mul,one_mul,mul_assoc]
    omega
  have hk : 2*(p*n+(d*n+c*n))+r*n+1 ≤ K*n := by
    unfold K
    simp only [add_mul,one_mul,mul_assoc,mul_add]
    omega
  have test := Comparison.test_of_near (power_card hx n) (power_coeff hu n) hk near
  have ap := Comparison.of_test (power_card hx n)
    (fun i x => Maps.signed_value (hs i) (power_coeff hv n) (power_card hy n) x) hh test
  apply from_signed (d := d*n) hs (Coeff.one (n := 0)) card
  simpa only [one_mul] using ap

theorem RadixCompare.monotone (hD : 2 ≤ D) (even : Even D)
    {s : ℕ} (hu : ∀ x, Coeff r (u x)) (hv : ∀ y, Coeff s (v y))
    (h : RadixCompare D L u M v) (φ : Point ℚ S) (m : φ.Modular) :
    φ (Raw.of L u).obj ≤ φ (Raw.of M v).obj := by
  have height (y : Y) : Height s (v y) := (Stamp.Lattice.pow_coeff s).mul (hv y)
  exact m _ _ (to_order height (h.dyadic hD even hu hv))

end AtgCheck.Paper
