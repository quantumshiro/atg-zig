import AtgCheck.Modular
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels

/-! A modular spectral point respects finite menus. A product of n
offers depends only on the multiplicities in a finite menu. The number
of different products is therefore polynomial in n. -/
noncomputable section
namespace AtgCheck.MenuPoint
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorClass
open Filter Topology
open scoped Classical Pointwise
variable {K S : Type} [Field K]

private lemma menu_card {M : Type*} [CommMonoid M] (V : Set M) (hv : V.Finite) (n : ℕ) :
    Nat.card ↥(V^n) ≤ (n+1)^Nat.card V := by
  let := hv.fintype
  have encode (m : ℕ) (w : M) (h : w ∈ V^m) :
      ∃ a : V → Fin (m+1), (∏ i : V, i.val ^ (a i).val) = w := by
    induction m generalizing w with
    | zero =>
      rw [pow_zero] at h
      exact ⟨fun _ => 0, by simp [show w = 1 from h]⟩
    | succ m ih =>
      rw [pow_succ] at h
      obtain ⟨x,hx,y,hy,rfl⟩ := h
      obtain ⟨a,ha⟩ := ih x hx
      let j : V := ⟨y,hy⟩
      refine ⟨fun i => ⟨(a i).val + if i = j then 1 else 0,by
        have := (a i).isLt; split <;> omega⟩,?_⟩
      simp only [pow_add, Finset.prod_mul_distrib, ha]
      simp [pow_ite, j]
  let eval (a : V → Fin (n+1)) : M := ∏ i : V, i.val ^ (a i).val
  choose code correct using fun w : ↥(V^n) => encode n w.val w.property
  have inject : Function.Injective code := fun i j h => Subtype.ext
    ((correct i).symm.trans ((congrArg eval h).trans (correct j)))
  simpa only [Nat.card_fun, Nat.card_fin] using Nat.card_le_card_of_injective code inject

private lemma kill_poly {x y : ℝ} (hy : 0 < y) (k : ℕ)
    (bound : ∀ n : ℕ, x^n ≤ ((n:ℝ)+1)^k * y^n) : x ≤ y := by
  by_contra! h
  let r := x/y
  have hr : 1 < r := (one_lt_div hy).mpr h
  have hn := (tendsto_pow_const_div_const_pow_of_one_lt k hr).const_mul r
  rw [mul_zero] at hn
  obtain ⟨n,hn⟩ := ((tendsto_add_atTop_nat 1).eventually
    (hn.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))).exists
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), pow_succ, one_mul, mul_comm r,
    mul_lt_mul_iff_left₀ hr0] at hn
  rw [Nat.cast_add, Nat.cast_one] at hn
  unfold r at hn
  rw [div_pow, lt_div_iff₀ (by positivity)] at hn
  exact hn.not_ge (bound n)

variable [Finite S] [Nonempty S] {φ : Point K S} {V : Set (Obj K S)} {x : Obj K S}

lemma menu_le [Fintype V] (hφ : φ.Modular) (hl : Live V)
    (tx : AsymptoticOrder {x} V) : φ x ≤ ∑ v : V, φ v.val := by
  let U := ∑ v : V, tensorClass v.val
  obtain ⟨y,hy⟩ := tensorClass_onto U
  have offer (z) (hz : z ∈ V) : y.Res z := by
    rw [← tensorClass_le, hy]
    exact Finset.single_le_sum (f := fun v : V => tensorClass v.val)
      (fun i _ => TensorClass.nonneg _) (Finset.mem_univ ⟨z,hz⟩)
  have live : y ≠ 0 := by
    obtain ⟨z,hz,hz'⟩ := hl
    exact (offer z hz).ne hz'
  have compare : AsymptoticOrder V {y} := Dominated.tx (fun z hz => ⟨_,rfl, offer z hz⟩)
  have le := hφ _ _ (tx.trans compare (Live.singleton live))
  apply le.trans
  rw [← φ.value_tensorClass y, hy]
  simp [U, map_sum, Point.value_tensorClass]

theorem menu_max (hφ : φ.Modular) (hv : V.Finite) (hl : Live V)
    (tx : AsymptoticOrder {x} V) : ∃ y ∈ V, φ x ≤ φ y := by
  obtain ⟨z,hz,hz'⟩ := hl
  obtain ⟨y,hy,top⟩ := Set.exists_max_image V φ hv ⟨z,hz⟩
  refine ⟨y,hy,kill_poly ((φ.pos hz').trans_le (top z hz)) (Nat.card V) (fun n => ?_)⟩
  have each (m : ℕ) (w) (hw : w ∈ V^m) : φ w ≤ φ y ^ m := by
    induction m generalizing w with
    | zero =>
      rw [pow_zero] at hw
      rw [show w = 1 from hw, φ.property.one, pow_zero]
    | succ m ih =>
      rw [pow_succ] at hw
      obtain ⟨u,hu,v,hv',rfl⟩ := hw
      rw [φ.mul,pow_succ]
      exact mul_le_mul (ih u hu) (top v hv') (φ.nonneg v) (pow_nonneg (φ.nonneg y) _)
  have ord := tx.pow n
  rw [Set.singleton_pow] at ord
  let := (Menu.finite_pow hv n).fintype
  rw [← φ.pow]
  refine (menu_le hφ (Live.pow ⟨z,hz,hz'⟩ n) ord).trans ?_
  refine (Finset.sum_le_sum (fun w _ => each n w.val w.property)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast menu_card V hv n)
    (pow_nonneg (φ.nonneg y) _)

omit [Finite S] [Nonempty S] in
private lemma log_nonneg (φ : Point K S) (x : Obj K S) : 0 ≤ Real.logb 2 (φ x) := by
  by_cases hx : x = 0
  · simp [hx,φ.property.zero]
  exact Real.logb_nonneg (by norm_num) (φ.one_le hx)

omit [Finite S] [Nonempty S] in
private lemma log_mono (φ : Point K S) {x y : Obj K S} (h : φ x ≤ φ y) :
    Real.logb 2 (φ x) ≤ Real.logb 2 (φ y) := by
  by_cases hx : x = 0
  · simpa [hx,φ.property.zero] using log_nonneg φ y
  exact Real.logb_le_logb_of_le (by norm_num) (φ.pos hx) h

theorem log_price (h : φ.Modular) : IsPrice (fun x => Real.logb 2 (φ x)) where
  zero := by simp [φ.property.zero]
  nonneg := log_nonneg φ
  mul hx hy := by rw [φ.mul,Real.logb_mul (φ.pos hx).ne' (φ.pos hy).ne']
  res hxy := log_mono φ (φ.res hxy)
  tx hv hl tx := by
    obtain ⟨y,hy,le⟩ := menu_max h hv hl tx
    exact ⟨y,hy,log_mono φ le⟩

theorem normalized (φ : Point K S) :
    φ.Modular ↔ ∃ p : Price K S, p.width id = 1 ∧ ∀ x, p.ρ x = φ x := by
  constructor
  · intro m
    let p : Price K S := ⟨_,log_price m⟩
    refine ⟨p,?_,fun x => ?_⟩
    · change Real.logb 2 (φ (coin K S)) = 1
      rw [φ.bit,Real.logb_self_eq_one (by norm_num)]
    · by_cases hx : x = 0
      · rw [hx,p.ρ_zero,φ.property.zero]
      rw [p.ρ_of hx]
      exact Real.rpow_logb (by norm_num) (by norm_num) (φ.pos hx)
  · rintro ⟨p,_,e⟩ x y h
    rw [← e,← e]
    exact price_modular _ h

omit [Nonempty S] in
theorem finite (p : Obj K S → ℝ) : IsPrice p ↔ ModScale p := by
  refine ⟨fun h => finite_modular ⟨p,h⟩,?_⟩
  rintro (hz | ⟨φ,hφ,a,ha,h⟩)
  · rw [show p = (0 : Price K S).val from funext hz]
    exact (0 : Price K S).spec
  cases isEmpty_or_nonempty S
  · have zero (x : Obj K S) : p x = 0 := by
      rw [h]
      by_cases hx : x = 0
      · simp [hx,φ.property.zero]
      have eq : φ x = 1 := by
        apply le_antisymm _ (φ.one_le hx)
        rw [← φ.property.one]
        obtain ⟨r,rfl⟩ := x.exists_rep
        exact φ.res (Obj.Res.pure one_ne_zero (by
          refine ⟨∅,r.val (Classical.choose (Raw.exists_ne hx)),fun _ _ => 1,
            fun s => isEmptyElim s,fun y => ?_⟩
          have same : y = Classical.choose (Raw.exists_ne hx) :=
            r.lay.separate fun s => isEmptyElim s
          simp [same]))
      simp [eq]
    rw [show p = (0 : Price K S).val from funext zero]
    exact (0 : Price K S).spec
  · let v : Price K S := ⟨_,log_price hφ⟩
    rw [show p = (v.scale a ha.le).val from funext h]
    exact (v.scale a ha.le).spec

/- An arbitrary site set is recovered by finite projections which fix
the support of each particular tensor eventually. -/
omit [Finite S] [Nonempty S] in
theorem system (p : Obj K S → ℝ) : IsPrice p ↔ IsModRates p := by
  refine ⟨fun h => all_modular ⟨p,h⟩,fun h => ?_⟩
  have lift (s : Finset S) (f : S → s) :
      IsPrice (fun x => p (Obj.map (fun a => (f a).val) x)) := by
    let v : Price K s := ⟨_, (finite _).mpr (h s)⟩
    have e : ∀ x, p (Obj.map (fun a => (f a).val) x) = (v.pull f) x := by
      intro x
      change p (Obj.map _ x) = p (Obj.map (Subtype.val : s → S) (Obj.map f x))
      rw [Obj.map_map]; rfl
    rw [funext e]
    exact (v.pull f).spec
  cases isEmpty_or_nonempty S with
  | inl e =>
    have h' := lift ∅ (fun i => isEmptyElim i)
    simpa only [show (fun a : S => ((fun i : S => isEmptyElim i : S → (∅ : Finset S)) a).val) =
      id from funext fun a => isEmptyElim a, Obj.map_id] using h'
  | inr e =>
    let o := Classical.arbitrary S
    let proj (s : Finset S) (a : S) : ↥(insert o s) :=
      if h : a ∈ insert o s then ⟨a,h⟩ else ⟨o,Finset.mem_insert_self ..⟩
    let g (s : Finset S) (a : S) := (proj s a).val
    let q (s : Finset S) (x : Obj K S) := p (Obj.map (g s) x)
    have tends : Tendsto q atTop (𝓝 p) := by
      apply tendsto_pi_nhds.mpr
      intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop x.finite_supp.toFinset] with s hs
      have agree : Set.EqOn (g s) id x.supp := by
        intro a ha
        have hh : a ∈ insert o s := Finset.mem_insert_of_mem (hs (by simpa))
        simp only [g,proj,dif_pos hh,id_eq]
      simp only [q, Obj.map_congr agree, Obj.map_id]
    exact Price.closed.mem_of_tendsto tends (Eventually.of_forall fun s => lift _ (proj s))

end AtgCheck.MenuPoint
