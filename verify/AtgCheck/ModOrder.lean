import AtgCheck.UnitSeparation

/-! The order on mutual-restriction classes and its spectral test. -/
noncomputable section
namespace AtgCheck.MenuPoint
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Pointwise
variable {K S : Type} [Field K] [Finite S] [Nonempty S]

omit [Finite S] [Nonempty S] in
theorem restrict {x y : Obj K S} (h : y.Res x) : BelowMod x y := by
  apply Dominated.tx
  rintro z rfl
  exact ⟨_,rfl,h⟩

theorem price_iff (x y : Obj K S) :
    BelowMod x y ↔ ∀ p : Price K S, p.ρ x ≤ p.ρ y := by
  refine ⟨fun h p => price_modular p h,fun h => ?_⟩
  by_cases hx : x = 0
  · rw [hx]
    exact restrict (Obj.Res.zero _)
  have hy : y ≠ 0 := by
    intro e
    have hp := h 0
    rw [e, Price.ρ_zero] at hp
    exact ((0:Price K S).pos_ρ hx).not_ge hp
  apply AsymptoticOrder.of_prices _ _ (Set.finite_singleton _) (Live.singleton hx)
    (Set.finite_singleton _) (Live.singleton hy)
  rintro p _ rfl
  exact ⟨_,rfl, by
    have hp := h p
    rw [p.ρ_of hx, p.ρ_of hy] at hp
    exact le_of_not_gt fun hg =>
      (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hg).not_ge hp⟩

omit [Nonempty S] in
theorem comparison [Nontrivial S] (x y : Obj K S) :
    BelowMod x y ↔ ∀ φ : Point K S, φ.Modular → φ x ≤ φ y := by
  refine ⟨fun h φ m => m x y h,fun h => ?_⟩
  by_cases hx : x = 0
  · rw [hx]
    exact restrict (Obj.Res.zero _)
  have hy : y ≠ 0 := by
    intro e
    obtain ⟨φ,m⟩ := exists_modular K S
    have hp := h φ m
    rw [e,φ.property.zero] at hp
    exact (φ.pos hx).not_ge hp
  apply (price_iff _ _).mpr
  intro p
  rw [p.ρ_of hx,p.ρ_of hy]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rcases finite_modular p with hz | ⟨φ,m,a,ha,eq⟩
  · exact (hz x).le.trans (hz y).ge
  · refine (eq x).le.trans (le_trans ?_ (eq y).ge)
    exact mul_le_mul_of_nonneg_left
      (Real.logb_le_logb_of_le (by norm_num) (φ.pos hx) (h φ m)) ha.le

def rel (x y : TensorClass K S) : Prop :=
  ∀ p : Price K S, Full.value p x ≤ Full.value p y

theorem rel_iff (x y : Obj K S) : rel (tensorClass x) (tensorClass y) ↔ BelowMod x y :=
  (price_iff x y).symm

section Ops
variable [CommSemiring (TensorClass K S)] (ops : TensorClassOps K S)
include ops
lemma soft_add (p : Price K S) (x z : TensorClass K S) :
    SoftEq (p.width id) (Full.value p (x+z)) (fun i : Bool => Full.value p (cond i x z)) := by
  obtain ⟨X,_,L,t,hr,ht⟩ := (readingRules K S).exists_rep (cond · x z)
  have e : tensorClass (Raw.of L (∑ j, t j)).obj = x+z := by
    rw [ops.direct L t hr, Fintype.sum_bool, ht, ht]; rfl
  rw [← e]
  simp_rw [← ht]
  exact Full.soft p L t hr

lemma rel_add (x y z : TensorClass K S) (h : rel x y) : rel (x+z) (y+z) := by
  intro p
  have a := soft_add ops p x z
  have b := soft_add ops p y z
  unfold SoftEq at a b
  split at a
  next hw =>
    rw [if_pos hw] at b
    apply (Real.rpow_le_rpow_iff (Full.nn p _) (Full.nn p _) (inv_pos.mpr hw)).mp
    rw [a,b]
    apply Finset.sum_le_sum
    intro i _
    cases i
    · exact le_rfl
    · exact Real.rpow_le_rpow (Full.nn p x) (h p) (inv_nonneg.mpr hw.le)
  next hw =>
    rw [if_neg hw] at b
    obtain ⟨nn,le⟩ := (b _).mp le_rfl
    apply (a _).mpr
    refine ⟨nn,?_⟩
    rintro (_|_)
    · exact le false
    · exact (h p).trans (le true)

omit [Nonempty S] in
lemma rel_mul (x y z : TensorClass K S) (h : rel x y) : rel (x*z) (y*z) := by
  intro p
  obtain ⟨x,rfl⟩ := tensorClass_onto x
  obtain ⟨y,rfl⟩ := tensorClass_onto y
  obtain ⟨z,rfl⟩ := tensorClass_onto z
  rw [← ops.mul,← ops.mul,Full.value_tensorClass,Full.value_tensorClass,p.ρ_mul,p.ρ_mul]
  exact mul_le_mul_of_nonneg_right (h p) (p.nonneg_ρ z)

lemma rel_nat [Nontrivial S] (m n : ℕ) :
    rel (m : TensorClass K S) n ↔ m ≤ n := by
  have diag (k : ℕ) : tensorClass (Raw.label K (id : S → S) (Fin k)).obj = k := by
    simpa only [Fintype.card_fin] using ops.diag (Fin k)
  rw [← diag,← diag, rel_iff, comparison]
  constructor
  · intro h
    obtain ⟨φ,mφ⟩ := exists_modular K S
    have le := h φ mφ
    rw [φ.diag,φ.diag,Fintype.card_fin,Fintype.card_fin] at le
    exact_mod_cast le
  · intro h φ _
    rw [φ.diag,φ.diag,Fintype.card_fin,Fintype.card_fin]
    exact_mod_cast h
end Ops

end AtgCheck.MenuPoint
