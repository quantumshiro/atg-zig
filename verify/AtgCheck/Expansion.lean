import AtgCheck.Push
import AtgCheck.BlockTicket

/-! Pass from actual dyadic maps to a small dictionary of integral
restriction vectors with exponential bounds on their unscaled entries. -/
noncomputable section
namespace AtgCheck.Paper
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter
open scoped Classical Pointwise
variable {S X Y : Type} [Fintype X] {u : X → ℚ} {L : Layout S X}
  {v : Obj ℚ S} {m n : ℕ}

def Expansion (L : Layout S X) (u : X → ℚ) (v : Obj ℚ S) : Prop :=
  ∃ Q : ℕ, ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, 0 < k → ∀ᶠ n : ℕ in atTop,
    ∃ (I : Type) (_ : Fintype I), (Fintype.card I : ℝ) ≤ 2^(ε*n) ∧
      ∃ (w : I → (Fin n → X) → ℚ) (z : I → ℤ), (∀ i x, Coeff (Q*n) (w i x)) ∧
        (∀ i, (v^n).Res (Raw.of (L.pow n) (w i)).obj) ∧
        ∀ x, Near (k*n) (tpow u n x) (∑ i, 2^z i * w i x)

theorem Compare.expansion [Fintype Y] [Fintype S] [Nonempty S]
    {M : Layout S Y} {a : Y → ℚ} {r : ℕ} (hv : ∀ y, Height r (a y))
    (h : Compare L u M a) : Expansion L u (Raw.of M a).obj := by
  let p := Nat.clog 2 (Fintype.card Y)
  have hy : Fintype.card Y ≤ 2^p := (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
  let b (y : Y) := (2:ℚ)^r * a y
  have hb : ∀ y, Coeff (r+r) (b y) := hv
  refine ⟨p+(r+r),fun ε he k hk => ?_⟩
  obtain ⟨H,hH⟩ := h (ε/2) (by positivity) k hk
  filter_upwards [hH, planes_cost H S (half_pos he)] with n st cp
  obtain ⟨I,_,hi,t,z,hs,near⟩ := st.signed
  let w (i : I) := (t i).run (tpow b n)
  have hw (i : I) (x) : w i x = 2^(r*n) * (t i).run (tpow a n) x := by
    simp only [w, b, Maps.run, power_scale, pow_mul, Finset.mul_sum, mul_assoc]
  refine ⟨I,inferInstance,?_,w,fun i => z i - (r*n:ℕ),fun i x => ?_,fun i => ?_,fun x => ?_⟩
  · refine hi.trans ?_
    rw [show ε*n = ε/2*n + ε/2*n by ring, Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left cp (by positivity)
  · rw [add_mul]
    exact Maps.signed_value (hs i) (power_coeff hb n) (power_card hy n) x
  · let s := Classical.arbitrary S
    have eq : w i = ((t i).scale s (2^(r*n))).run (tpow a n) := by
      funext x
      rw [Maps.scale_run, hw]
    rw [eq, ← Raw.power_obj]
    exact Maps.res _ _
  · have e (i : I) : 2^(z i - (r*n:ℕ)) * w i x = 2^z i * (t i).run (tpow a n) x := by
      rw [hw, ← mul_assoc, ← zpow_natCast (2:ℚ) (r*n), ← zpow_add₀ (by norm_num : (2:ℚ) ≠ 0),
        sub_add_cancel]
    simp_rw [e]
    exact near x

def ungroup (m n : ℕ) (X : Type) :
    (Fin n → Fin m → X) ≃ (Fin (n*m) → X) :=
  (Equiv.curry (Fin n) (Fin m) X).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl X))

omit [Fintype X] in
lemma ungroup_power (u : X → ℚ) (x : Fin n → Fin m → X) :
    tpow (tpow u m) n x = tpow u (n*m) (ungroup m n X x) := by
  simp only [tpow_apply]
  rw [← Fintype.prod_prod_type' (fun i j => u (x i j))]
  apply Fintype.prod_equiv finProdFinEquiv
  intro p
  simp [ungroup, Function.uncurry]

lemma ungroup_obj (L : Layout S X) (w : (Fin (n*m) → X) → ℚ) :
    (Raw.of ((L.pow m).pow n) (fun x => w (ungroup m n X x))).obj =
      (Raw.of (L.pow (n*m)) w).obj := by
  refine Raw.obj_eq.mpr (.inl ⟨ungroup m n X,?_,fun _ => rfl⟩)
  intro s x y h i
  exact h _ _

lemma Expansion.pow (h : Expansion L u v) (hm : 0 < m) :
    Expansion (L.pow m) (tpow u m) (v^m) := by
  obtain ⟨Q,hQ⟩ := h
  refine ⟨Q*m,fun ε he k hk => ?_⟩
  have large : Tendsto (fun n : ℕ => n*m) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hm) tendsto_id
  filter_upwards [large.eventually (hQ (ε/m) (by positivity) k hk)] with n hn
  obtain ⟨I,_,hi,w,z,hw,hr,near⟩ := hn
  refine ⟨I,inferInstance,?_,fun i x => w i (ungroup m n X x),z,
    fun i x => ?_,fun i => ?_,fun x => ?_⟩
  · change (Fintype.card I:ℝ) ≤ 2^(ε/m*↑(n*m:ℕ)) at hi
    rw [Nat.cast_mul, mul_comm (n:ℝ), ← mul_assoc, div_mul_cancel₀ _ (by positivity)] at hi
    exact hi
  · rw [show Q*m*n = Q*(n*m) by ring]
    exact hw i _
  · rw [ungroup_obj, ← pow_mul, mul_comm m n]
    exact hr i
  · rw [ungroup_power]
    exact (near _).mono (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hm))

theorem Sequence.toSpan (seq : Sequence L u v) :
    AsymptoticSpan (Raw.of L u).obj {v} := by
  by_cases hv : v = 0
  · subst v
    obtain ⟨Q,_,h⟩ := seq
    obtain ⟨n, ⟨scale,hs,_,hu,I,_,_,w,z,_,hr,near⟩,hn⟩ :=
      ((h 1 one_pos (Q+1)).and (eventually_ge_atTop 1)).exists
    have eq (i : I) : w i = 0 := by
      apply (Raw.obj_zero (r := Raw.of (L.pow n) (w i))).mp
      by_contra ne
      exact (hr i).ne ne (zero_pow (by omega : n ≠ 0))
    have et : tpow u n = 0 := by
      funext x
      have h' := near x
      simp only [eq, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h'
      have e := Comparison.integral_near_zero (hu x)
        (h'.mono (show Q*n+1 ≤ (Q+1)*n by rw [add_mul,one_mul]; omega))
      exact (mul_eq_zero.mp e).resolve_left hs
    have hx : (Raw.of L u).obj^n = 0 := by
      rw [← Raw.power_obj, Raw.obj_zero]
      exact et
    rw [eq_zero_of_pow_eq_zero hx]
    exact AsymptoticSpan.zero _
  exact seq.span hv

end AtgCheck.Paper
