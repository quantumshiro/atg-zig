import AtgCheck.LiftSequence
import OAI.NumberTheory.Transcendence.TensorRate.Copy.Bounds

/-! Discharge the exact Copy.Lifting interface in the OpenAI tree.
Its hypotheses use a non-strict inequality at normalized prices and
binary absolute tolerance even when the lattice has another radix. -/
noncomputable section
namespace AtgCheck.Lift
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open Filter Paper
open scoped Classical Pointwise

open TensorRate.Copy
variable {K X Y S : Type} [RCLike K] {q D h n k : ℕ}

lemma noise (hd : 2 ≤ D) (t : ℚ) (a : K)
    (e : Noise (some D) (D*q) h ((t:K)-a)) :
    ∃ p z : ℚ, (↑(t-p-z):K) = a ∧ Divides D q p ∧
      Clears D h z ∧ |(D:ℚ)^q * z| ≤ 1 := by
  obtain ⟨u,small,⟨m,hm⟩,⟨r,hr⟩⟩ := e
  let z := (D:ℚ)^(-(h:ℤ)) * m
  let p := (D:ℚ)^(D*q) * r
  have idz : (z:K) = u := by
    simp only [z,Rat.cast_mul,Rat.cast_zpow,Rat.cast_natCast,Rat.cast_intCast,hm]
  have idp : (p:K) = t-a-u := by
    simp only [p,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_intCast,hr,zpow_natCast]
  refine ⟨p,z,?_,Divides.mono (e := D*q) ⟨r,rfl⟩
    (Nat.le_mul_of_pos_left _ (by omega)),?_,?_⟩
  · rw [Rat.cast_sub,Rat.cast_sub,idz,idp]
    ring
  · have ne : (D:ℚ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
    exact ⟨m,by simp [z,ne]⟩
  rw [← idz,← RCLike.ofReal_ratCast,RCLike.norm_ofReal] at small
  have bound : (D:ℝ)^q ≤ (2:ℝ)^(D*q) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.lt_two_pow_self.le) q
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_abs,Rat.cast_one,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,abs_mul,
    abs_of_nonneg (show (0:ℝ) ≤ D^q by positivity)]
  exact (mul_le_mul bound small (abs_nonneg _) (by positivity)).trans
    (mul_inv_cancel₀ (by positivity)).le

variable [Fintype S] [Nontrivial S] [Fintype X] [Fintype Y]

lemma ordinary {L : Layout S X} {M : Layout S Y} (v : Y → ℤ) {a : (Fin n → X) → K}
    (le : ∀ p : Price K S, p.width id = 1 →
      p.ρ (tensorObj (L.pow n) a) ≤ p.ρ (tensorObj M (fun i => (v i : K))) ^ n) :
    Domination L M (fun i => (v i : ℚ)) a := by
  have nf := not_nf_real_card _ (algebraMap ℝ K).injective
  intro φ
  obtain ⟨p,hp,e⟩ := Full.priced_nf (RingHom.id K) nf φ
  simp only [base_id] at e
  simpa only [e,Rat.cast_intCast] using le p hp

omit [Fintype X] [Fintype Y] in
lemma pay {x y : Obj ℚ S} (hx : x ≠ 0) (hy : y ≠ 0)
    (le : BelowMod x (y * coin ℚ S ^ k)) :
    AsymptoticOrder {x} {y * (Raw.label ℚ id (Fin (2^k))).obj} ∧
      (k = 0 → AsymptoticOrder {x} {y}) ∧
      ∀ p : Price ℚ S, p x ≤ p y + k * p.width id := by
  refine ⟨(MenuPoint.comparison _ _).mpr ?_,fun hk => ?_,fun p => ?_⟩
  · intro φ m
    have h := (MenuPoint.comparison _ _).mp le φ m
    rw [φ.mul,φ.pow,φ.bit] at h
    rwa [φ.mul,φ.diag,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  · simpa only [BelowMod,hk,pow_zero,mul_one] using le
  have h := (MenuPoint.price_iff _ _).mp le p
  have z := pow_ne_zero k (coin_ne (K := ℚ) (S := S))
  rw [p.ρ_of hx,p.ρ_of (mul_ne_zero hy z),p.mul hy z,p.pow] at h
  exact le_of_not_gt fun hg =>
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hg).not_ge h


/-- OpenAI's non-strict, two-mode formulation, including the conclusion
at every rational price and the direct label of cardinality 2^k. -/
theorem lifting : Copy.Lifting where
  lift F S X Y _ _ _ _ _ L M t v ht hv m hm k seq := by
    let T := fun i => (t i : ℚ)
    let V := fun i => (v i : ℚ)
    have tv (i) : Whole (T i) := ⟨t i,rfl⟩
    have vv (i) : Whole (V i) := ⟨v i,rfl⟩
    have nt : T ≠ 0 := by
      intro e
      apply ht
      funext i
      exact_mod_cast (show (t i:ℚ) = 0 from congrFun e i)
    have nv : V ≠ 0 := by
      obtain ⟨i,hi⟩ := hv
      intro e
      have z : v i = 0 := by exact_mod_cast (show (v i:ℚ) = 0 from congrFun e i)
      simp [z] at hi
    apply pay (Raw.obj_ne.mpr nt) (Raw.obj_ne.mpr nv)
    cases m with
    | none =>
      have le : BelowMod (Raw.of L T).obj (Raw.of M V).obj := by
        refine small_error (F := F) tv vv nv fun R => frequently_atTop.mpr fun n₀ => ?_
        obtain ⟨n,hn,h,_,a,near,all⟩ := seq R 1 one_pos n₀
        refine ⟨n,hn,a,ordinary v all,fun i => ?_⟩
        simpa only [Noise,T,tpow_apply,Rat.cast_prod,Rat.cast_intCast] using near i
      refine (MenuPoint.comparison _ _).mpr fun φ m => ?_
      rw [φ.mul,φ.pow,φ.bit]
      exact ((MenuPoint.comparison _ _).mp le φ m).trans
        (le_mul_of_one_le_right (φ.nonneg _) (one_le_pow₀ (by norm_num)))
    | some D =>
      have hd : 2 ≤ D := hm.1
      refine two_errors (F := F) hd tv vv nv fun R ε he => frequently_atTop.mpr fun n₀ => ?_
      obtain ⟨n,hn,h,rate,a,near,all⟩ := seq (D*R) ε he n₀
      have data (i) : Noise (some D) (D*(R*n)) h ((↑(tpow T n i : ℚ):F) - a i) := by
        simpa only [T,tpow_apply,Rat.cast_prod,Rat.cast_intCast,mul_assoc] using near i
      choose p z eq payD clear small using fun i => noise hd _ _ (data i)
      let u (i : Fin n → X) := tpow T n i - p i - z i
      refine ⟨n,hn,h,u,p,z,?_,?_,fun i => ?_,payD,clear,small⟩
      · rw [show (fun i => (u i : F)) = a from funext eq]
        exact ordinary v all
      · simpa only [precisionCost,add_comm] using rate
      · unfold u
        ring

end AtgCheck.Lift
