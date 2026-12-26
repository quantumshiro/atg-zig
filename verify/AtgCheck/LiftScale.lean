import AtgCheck.LiftSelector

/-! A cofinal supply of short tests suffices for the full modular
preorder, with a linear number of selector bits. This is where the
outer repetition argument upgrades sparse powers to all large powers. -/
noncomputable section
namespace AtgCheck.Lift
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open Filter Paper
open scoped Classical Pointwise

variable {X S Y : Type} [Fintype X] {L : Layout S X} {T : X → ℚ} {v : Obj ℚ S}
  {Q k n H a b : ℕ}

def Offer (L : Layout S X) (T : X → ℚ) (v : Obj ℚ S) (Q k n H a : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ 2^a * 2^(k*n) ∧
    ∃ w : I → (Fin n → X) → ℚ, (∀ i x, Coeff (Q*n) (w i x)) ∧
      (∀ i, (v^n).Res (Raw.of (L.pow n) (w i)).obj) ∧ Stamp.Test H w (tpow T n)

def Available (L : Layout S X) (T : X → ℚ) (v : Obj ℚ S) (Q k : ℕ) : Prop :=
  ∀ R l : ℕ, 0 < l → ∃ᶠ m : ℕ in atTop, Offer L T v Q k (l*m) (R*(l*m)) m

lemma offer {W : Finset ((Fin b → Fin n → X) → ℚ)}
    (hi : W.card ≤ 2^a * 2^(k*(b*n)))
    (hw : ∀ w ∈ W, Buys (L.pow n) (v^n) (Q*n) b w)
    (test : ∀ f, (∀ x, Coeff H (f x)) → Kills f W →
      ∑ x, f x * ∏ i, tpow T n (x i) = 0) :
    Offer L T v Q k (b*n) H a := by
  let e := ungroup n b X
  let w (i : W) (x : Fin (b*n) → X) := i.val (e.symm x)
  refine ⟨W,inferInstance,by rwa [Fintype.card_coe],w,?_,?_,?_⟩
  · intro i x
    rw [show Q*(b*n) = Q*n*b by ring]
    exact (hw i.val i.prop).2 _
  · intro i
    rw [← ungroup_obj L (w i), show v^(b*n) = (v^n)^b by rw [← pow_mul,Nat.mul_comm]]
    have he : (fun x => w i (ungroup n b X x)) = i.val := by
      funext x
      exact congrArg i.val (e.symm_apply_apply x)
    rw [he]
    exact (hw i.val i.prop).1
  intro f hf kill
  have z := test (f ∘ e) (fun _ => hf _) (by
    intro u hu
    have h := kill ⟨u,hu⟩
    unfold dotProduct at h
    rw [← e.sum_comp] at h
    simp only [w,e,Equiv.symm_apply_apply] at h
    convert h using 2
    · exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)
    · rfl)
  unfold dotProduct
  rw [← e.sum_comp]
  simp only [Function.comp_apply] at z
  convert z using 1
  exact Finset.sum_congr rfl fun x _ => congrArg (f (e x) * ·) (ungroup_power T x).symm

lemma absorb (D : ℕ) : ∀ᶠ m : ℕ in atTop, D*m + 1 ≤ 2^m := by
  filter_upwards [poly_cost 2 (by norm_num : (0:ℝ)<1),eventually_ge_atTop D] with m e h
  rw [one_mul,Real.rpow_natCast] at e
  exact (show D*m+1 ≤ (m+1)^2 by nlinarith).trans (by exact_mod_cast e)

variable [Fintype S] [Nonempty S]

theorem Available.span (hv : v ≠ 0) (hx : Fintype.card X ≤ 2^Q)
    (ht : ∀ x, Coeff Q (T x)) (tests : Available L T v Q k) :
    AsymptoticSpan (Raw.of L T).obj {v * coin ℚ S ^ k} := by
  apply span_of_blocks (mul_ne_zero hv (pow_ne_zero _ coin_ne))
  intro c ε hc he
  obtain ⟨l,hl⟩ := exists_nat_gt (5/ε + 2)
  have hl' : 2 < (l : ℝ) := by
    have : 0 < 5/ε := by positivity
    linarith
  have hl0 : 2 < l := by exact_mod_cast hl'
  have hl1 : 0 < l := by omega
  have big : 5 < ε*l := by
    rw [mul_comm, ← div_lt_iff₀ he]; linarith
  obtain ⟨C,hC⟩ := exists_nat_gt c
  let P := k+Q+1
  let J := P+P+2+C
  let t := P*l
  let K := 20*J*t
  let D := 3*Q+Q+1+K
  obtain ⟨m,⟨I,_,hi,w,hw,hr,hf⟩,hm,hs⟩ :=
    ((tests (D+K) l hl1).and_eventually ((eventually_gt_atTop 0).and
      (absorb ((D+D)*l)))).exists
  let n := l*m
  have hn : 0 < n := Nat.mul_pos hl1 hm
  have cost : D*n+D*n+1 ≤ 2^m := by rwa [mul_assoc,add_mul] at hs
  have hd : 3*(Q*n) + Q*n + 1 + K*n ≤ D*n := by
    unfold D
    simp only [add_mul,one_mul,mul_assoc]
    omega
  rw [add_mul] at hf
  obtain ⟨I',_,card,y,z,hy,hv',near⟩ := spend (power_card hx n) hi hw hr hd hf
  refine ⟨n,m+m,P*n,K*n,J*n,t,1,hn,one_ne_zero,?_,?_,?_,?_,?_,?_,?_⟩
  · refine le_trans ?_ (Nat.le_mul_of_pos_left _ (show 0 < P by unfold P; omega))
    rw [← two_mul]
    exact Nat.mul_le_mul_right _ hl0.le
  · unfold n t
    rw [← mul_assoc,mul_comm (P*l)]
    exact Nat.mul_le_mul_right _ (by omega)
  · unfold J
    simp only [add_mul,two_mul]; omega
  · exact le_of_eq (by unfold K; ring)
  · rw [Nat.cast_mul J n]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact hC.le.trans (by exact_mod_cast (show C ≤ J by unfold J; omega))
  · unfold n
    push_cast
    rw [← mul_assoc]
    have : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    nlinarith
  refine ⟨power_card (hx.trans (Nat.pow_le_pow_right (by decide)
    (show Q ≤ P by unfold P; omega))) _,?_,I',inferInstance,?_,y,z,?_,?_,?_⟩
  · intro x
    simp only [one_mul]
    exact (power_coeff ht n x).mono (Nat.mul_le_mul_right _ (by unfold P; omega))
  · rw [pow_add]
    exact card.trans (Nat.mul_le_mul_right _ cost)
  · intro i x
    exact (hy i x).mono (by unfold P n; rw [add_mul,add_mul]; omega)
  · intro i
    rw [mul_pow, ← pow_mul]
    exact hv' i
  · simpa only [one_mul] using near

variable [Fintype Y] {M : Layout S Y} {V : Y → ℚ}

theorem Available.modular (hv : (Raw.of M V).obj ≠ 0) (hx : Fintype.card X ≤ 2^Q)
    (ht : ∀ x, Coeff Q (T x)) (hV : ∀ y, Coeff H (V y))
    (tests : Available L T (Raw.of M V).obj Q k) :
    BelowMod (Raw.of L T).obj ((Raw.of M V).obj * coin ℚ S ^ k) := by
  have span := tests.span hv hx ht
  let R := Raw.label ℚ (id : S → S) (Fin 2)
  let z := (Raw.of M V).prod (R.power k)
  have bound (i : z.X) : Height H (z.val i) := by
    have h (j : S → Fin 2) : Coeff 0 (shared S (Fin 2) ℚ j) := by
      unfold shared
      split
      · exact Coeff.one
      · exact Coeff.zero
    have c := (hV i.1).mul (power_coeff h k i.2)
    rw [zero_mul,add_zero] at c
    simpa only [pow_zero,div_one,zero_add] using!
      (height_of_frac (Nat.zero_le H) (c.mono (show H ≤ 0 + H by omega)))
  have e : z.obj = (Raw.of M V).obj * coin ℚ S ^ k := by
    rw [Raw.prod_obj,Raw.power_obj]
    rfl
  rw [← e] at span ⊢
  let := Fintype.ofFinite z.X
  exact to_order (M := z.lay) bound (of_span bound span)

end AtgCheck.Lift
