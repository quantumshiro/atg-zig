import AtgCheck.Laurent
import AtgCheck.Stamped

/-! Section 16.1. Add one local label per summand, use the direct
sum law on every site, and erase the labels by local contraction.
A common upper bound on width suffices in the logarithmic sum rule. -/
noncomputable section
namespace AtgCheck.Laurent
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology
open Filter Finset
variable {S X Y K I J : Type}
open AtgCheck.Readable

variable [Finite X] [Fintype J] [Finite I] [Nonempty I]

omit [Nonempty I] in
lemma erase [Field K] (g : I → S) (L : Layout S X) (t : J → X → K) :
    (stamp L t g).obj.Res (Raw.of L (∑ j, t j)).obj := by
  let := Fintype.ofFinite I
  apply Obj.res_obj.mpr
  have r := Layout.res_contract L (Layout.shared g J) (stamp L t g).val
  have e : (fun x => ∑ y, (stamp L t g).val (x,y)) = ∑ j, t j := by
    funext x
    simp only [Finset.sum_apply,tmul_apply]
    rw [sum_comm]
    simp
  rw [e] at r
  exact r

omit [Nonempty I] in
lemma tag [Field K] (g : I → S) (L : Layout S X) (t : J → X → K) (j : J) :
    (Raw.of L (t j)).obj.Res (Raw.of (L.prod (Layout.shared g J)) (piece t g j)).obj := by
  let M := Layout.shared g J
  have pure : (L.prod M).Pure (fun z => if z.2 = fun _ => j then (1:K) else 0) :=
    Layout.pure_eq (L.local_snd M) ((L.prod M).local_const M _)
  exact Obj.res_obj.mpr (Layout.res_pull_mul (t j) (L.local_fst M) pure)

lemma rho_mono [Field K] (p : Rates K S) {x y : Obj K S} (h : x.Res y) :
    p.ρ y ≤ p.ρ x := by
  obtain ⟨_,_,σ,_,_,q,e⟩ := p.big
  have le := q.ρ_res (h.base σ)
  simpa only [Price.ρ,Rates.ρ,Obj.base_eq_zero,e _] using le

omit [Finite X] [Finite I] [Nonempty I] in
lemma soft_le {v W D h : ℝ} {a r : J → ℝ} (hv : 0 ≤ v) (hw : 0 ≤ W) (hd : 0 < D)
    (le : W ≤ D) (e : SoftEq W v a)
    (ha : ∀ j, 0 ≤ a j) (bounds : ∀ j, a j ≤ (2:ℝ)^(r j))
    (total : ∑ j, (2:ℝ)^((r j-h)/D) ≤ 1) : v ≤ (2:ℝ)^h := by
  have low (j) : r j ≤ h := by
    have z := (single_le_sum (s:=univ) (f:=fun j => (2:ℝ)^((r j-h)/D))
      (fun _ _ => by positivity) (mem_univ j)).trans total
    have y := bit_le (z.trans_eq (Real.rpow_zero (2:ℝ)).symm)
    rw [div_le_iff₀ hd,zero_mul] at y
    exact sub_nonpos.mp y
  unfold SoftEq at e
  split at e
  next pos =>
    apply (Real.rpow_le_rpow_iff hv (by positivity) (inv_pos.mpr pos)).mp
    rw [e]
    calc
      _ ≤ ∑ j, (2:ℝ)^((r j-h)/D) * ((2:ℝ)^h)^W⁻¹ := by
        apply sum_le_sum
        intro j _
        apply (Real.rpow_le_rpow (ha j) (bounds j) (inv_nonneg.mpr hw)).trans
        rw [← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)),
          ← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)),
          ← Real.rpow_add (by norm_num : 0 < (2:ℝ))]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [← sub_le_iff_le_add,← sub_mul,← div_eq_mul_inv]
        rw [div_le_div_iff₀ pos hd]
        exact mul_le_mul_of_nonpos_left le (sub_nonpos.mpr (low j))
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_of_le_one_left (by positivity) total
  next =>
    exact (e _).mpr ⟨by positivity, fun j =>
      (bounds j).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (low j))⟩

theorem sum_cost [Field K] (p : Rates K S) (L : Layout S X) (t : J → X → K)
    (g : I → S) (supp : L.supp ⊆ Set.range g) {D h : ℝ} {r : J → ℝ}
    (hd : 0 < D) (width : p.width g ≤ D)
    (bounds : ∀ j, t j ≠ 0 → p (Raw.of L (t j)).obj ≤ r j)
    (total : ∑ j, (2:ℝ)^((r j-h)/D) ≤ 1) (live : ∑ j, t j ≠ 0) :
    p (Raw.of L (∑ j, t j)).obj ≤ h := by
  have e := (rates_rules p).direct g _ (support L g supp) (piece t g) (readers L t g)
  have nn (x : Obj K S) : 0 ≤ p.ρ x := by unfold Rates.ρ;split <;> positivity
  apply bit_le
  have mono := rho_mono p (erase g L t)
  rw [show p.ρ (Raw.of L (∑ j, t j)).obj = 2 ^ p (Raw.of L (∑ j, t j)).obj from
    if_neg (Raw.obj_ne.mpr live)] at mono
  apply mono.trans
  refine soft_le (nn _) (nonnegative p _) hd width e (fun _ => nn _) ?_ total
  intro j
  apply (rho_mono p (tag g L t j)).trans
  unfold Rates.ρ
  split
  · positivity
  rename_i ne
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (bounds j (Raw.obj_ne.mp ne))


/-- Equation (16.2). D can be any positive upper bound for the width
of the sites of the sum, simultaneously for all whole-plane systems. -/
theorem Bound.log_sum [Nonempty J] (L : Layout Plane X) (t : J → X → ℂ) (g : I → Plane)
    (supp : L.supp ⊆ Set.range g) {D : ℝ} (hd : 0 < D)
    (width : ∀ p : Rates ℂ Plane, p.d = dist → p.width g ≤ D)
    (r : J → ℝ) (bounds : ∀ j, Bound L (t j) (r j)) :
    Bound L (∑ j, t j) (D * Real.logb 2 (∑ j, (2:ℝ)^(r j/D))) := by
  intro p hp
  apply sum_cost p L t g supp hd (width p hp) (fun j => bounds j p hp)
  let u := ∑ j, (2:ℝ)^(r j/D)
  have pos : 0 < u := sum_pos (fun _ _ => by positivity) univ_nonempty
  have term (j) : (2:ℝ)^((r j - D*Real.logb 2 u)/D) = (2:ℝ)^(r j/D)/u := by
    rw [sub_div,mul_div_cancel_left₀ _ hd.ne',Real.rpow_sub (by norm_num : (0:ℝ)<2),
        Real.rpow_logb (by norm_num) (by norm_num) pos]
  change (∑ j, (2:ℝ)^((r j - D*Real.logb 2 u)/D)) ≤ 1
  simp only [term,← Finset.sum_div]
  exact (div_self pos.ne').le

theorem Bound.sum [Nonempty J] (L : Layout Plane X) (t : J → X → ℂ) (g : I → Plane)
    (supp : L.supp ⊆ Set.range g) {D w : ℝ}
    (width : ∀ p : Rates ℂ Plane, p.d = dist → p.width g ≤ D)
    (bounds : ∀ j, Bound L (t j) w) :
    Bound L (∑ j, t j) (w + D * bits J) := by
  intro p hp live
  obtain ⟨j,hj,le⟩ := (rates_rules p).sum g L supp t live
  exact le.trans (add_le_add (bounds j p hp hj)
    (mul_le_mul_of_nonneg_right (width p hp) (bits_nonneg _)))

end AtgCheck.Laurent
