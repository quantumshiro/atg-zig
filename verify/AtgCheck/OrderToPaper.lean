import AtgCheck.Palette
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Composition

/-! From OpenAI's comparison to the dyadic restrictions of Definition 5.1.
Uses a polynomial number of indicator maps for each word and the quantitative
transference lemma from Comparison. -/
noncomputable section
namespace AtgCheck.Paper
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter Topology
open scoped Classical Pointwise
variable {S X Y : Type} [Fintype S] [Fintype X] [Fintype Y]
  {M : Layout S Y} {L : Layout S X} {u : X → ℚ} {v : Y → ℚ}
  {P : Set ℚ} {n p q r k d : ℕ}

lemma power_card (hx : Fintype.card X ≤ 2^p) (n : ℕ) :
    Fintype.card (Fin n → X) ≤ 2^(p*n) := by
  rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
  exact Nat.pow_le_pow_left hx _

omit [Fintype Y] in
lemma power_coeff (hv : ∀ y, Coeff r (v y)) (n : ℕ) (y : Fin n → Y) :
    Coeff (r*n) (tpow v n y) := by
  have h := Coeff.prod (b := fun _ : Fin n => r) (fun i => hv (y i))
  simpa only [tpow, tpi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm n r]
    using h

omit [Fintype Y] in
lemma power_scale (v : Y → ℚ) (c : ℚ) (n : ℕ) (y : Fin n → Y) :
    tpow (fun t => c * v t) n y = c^n * tpow v n y := by
  simp [tpow, tpi, Finset.prod_mul_distrib]

lemma poly_cost (m : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((n : ℝ)+1)^m ≤ (2:ℝ)^(ε*n) := by
  let b := (2:ℝ)^ε
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) he
  have t := (tendsto_pow_const_div_const_pow_of_one_lt m hb).const_mul b
  rw [mul_zero] at t
  filter_upwards [(tendsto_add_atTop_nat 1).eventually
    (t.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))] with n h
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), pow_succ, one_mul, mul_comm b,
    mul_lt_mul_iff_left₀ (by positivity : 0 < b)] at h
  rw [Real.rpow_mul_natCast (by norm_num)]
  simpa using h.le

lemma palette_cost (hf : P.Finite) {ε : ℝ} (he : 0 < ε) (S : Type) [Fintype S] :
    ∀ᶠ n : ℕ in atTop, (Nat.card (S → ↥(P^n)) : ℝ) ≤ (2:ℝ)^(ε*n) := by
  filter_upwards [poly_cost (Nat.card P * Nat.card S) he] with n h
  obtain ⟨hp,card⟩ := Stamp.count_palette hf n
  rw [Nat.card_fun]
  apply le_trans _ h
  rw [pow_mul]
  exact_mod_cast Nat.pow_le_pow_left card (Nat.card S)

variable [Nonempty S]

omit [Fintype X] in
lemma from_signed {I : Type} [Fintype I] {a : I → Maps M L} (ha : ∀ i, (a i).Signed)
    {z : ℚ} (hz : Coeff r z) {b : ℝ} (hc : (Fintype.card I : ℝ) ≤ 2^b)
    (h : Comparison.Approx k d (fun i x => z * (a i).run v x) u) :
    Stage L u M v k (d+r) b := by
  obtain ⟨l,hl,c,hh,hn⟩ := h
  let s₀ := Classical.arbitrary S
  refine ⟨I, inferInstance, hc, fun i => (a i).scale s₀ (c i * z / 2^l), fun i => ?_, fun x => ?_⟩
  · apply (ha i).scale
    exact height_of_frac (by omega) (((hh i).mul hz).mono (by omega))
  · simp only [Maps.scale_run]
    have eq (i : I) : c i*z/2^l * (a i).run v x = c i/2^l * (z * (a i).run v x) := by ring
    simp_rw [eq]
    exact hn x

lemma extract {A : Set (Obj ℚ S)} {b : ℝ}
    (hx : Fintype.card X ≤ 2^p) (hy : Fintype.card Y ≤ 2^q)
    (hv : ∀ y, Height r (v y))
    (hc : ∀ t ∈ A, Placed M v n P t)
    (hp : P.Finite) (cost : (Nat.card (S → P) : ℝ) ≤ 2^b)
    (hd : 3*p + (q+2*r)*n + 1 + k ≤ d)
    (ht : Tests A (d+k : ℕ) b L u) :
    Stage L u (M.pow n) (tpow v n) k (d+r*n) (b+b) := by
  let := hp.fintype
  obtain ⟨W,wc,mem,test⟩ := (Comparison.tests_iff _ _ _).mp ht
  choose a signed kill using fun i : W => (hc _ (mem _ i.2)).spans
  let I := W × (S → P)
  let f (j : I) := a j.1 j.2
  let y' := fun i => (2:ℚ)^r * v i
  have eq (j : I) (x : X) :
      2^(r*n) * (f j).run (tpow v n) x = (f j).run (tpow y' n) x := by
    simp only [y', Maps.run, power_scale, pow_mul, Finset.mul_sum, mul_assoc]
  have card : (Fintype.card I : ℝ) ≤ (2:ℝ)^(b+b) := by
    rw [Nat.card_eq_fintype_card] at cost
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    simp only [I, Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]
    gcongr
  refine from_signed (a := f) (fun j => signed _ _) (Stamp.Lattice.pow_coeff (r*n)) card ?_
  refine Comparison.of_test hx (q := (q+2*r)*n) ?_ hd ?_
  · intro i x
    rw [eq]
    have c : ∀ y, Coeff (r+r) (y' y) := hv
    rw [show (q+2*r)*n = q*n + (r+r)*n by ring]
    exact Maps.signed_value (signed _ _) (power_coeff c _) (power_card hy _) x
  intro g hg h
  refine test g hg fun i => kill i g fun j => ?_
  have e := h (i,j)
  change (∑ x, g x * ((2:ℚ)^(r*n) * (a i j).run (tpow v n) x)) = 0 at e
  simp_rw [mul_left_comm (g _) ((2:ℚ)^(r*n))] at e
  rw [← Finset.mul_sum] at e
  exact (mul_eq_zero.mp e).resolve_left (by positivity)

theorem of_span (hv : ∀ y, Height r (v y))
    (h : AsymptoticSpan (Raw.of L u).obj {(Raw.of M v).obj}) :
    Compare L u M v := by
  intro ε he c _
  let p := Nat.clog 2 (Fintype.card X)
  let q := Nat.clog 2 (Fintype.card Y)
  let D := 3*p + (q+2*r) + 1 + c
  have hx : Fintype.card X ≤ 2^p := (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
  have hy : Fintype.card Y ≤ 2^q := (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
  obtain ⟨A, hf, ha, t⟩ := h (D+c : ℕ) (ε/2) (by positivity)
  obtain ⟨P,hp,hc⟩ := colors hf ha
  refine ⟨D + r, ?_⟩
  filter_upwards [t, palette_cost hp (half_pos he) S, eventually_ge_atTop 1] with n ht cost hn
  rw [add_mul, show ε * n = ε/2*n + ε/2*n by ring]
  apply extract (d := D*n) (power_card hx n) hy hv (hc n) (Stamp.count_palette hp n).1 cost
  · unfold D
    simp only [add_mul, one_mul, mul_assoc]
    omega
  rw [← add_mul, Nat.cast_mul]
  apply ht
  exact Raw.power_obj (Raw.of L u) n

theorem of_order (hv : ∀ y, Height r (v y))
    (h : AsymptoticOrder {(Raw.of L u).obj} {(Raw.of M v).obj}) :
    Compare L u M v :=
  of_span hv (h.buy (Set.mem_singleton _))

end AtgCheck.Paper
