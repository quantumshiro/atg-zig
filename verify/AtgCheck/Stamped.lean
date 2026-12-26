import OAI.NumberTheory.Transcendence.TensorRate.LabelCopyBound
import OAI.NumberTheory.Transcendence.TensorRate.CopyCost
import OAI.NumberTheory.Transcendence.TensorRate.CopyLaw
import OAI.NumberTheory.Transcendence.TensorRate.Blocks
import OAI.NumberTheory.Transcendence.TensorRate.FullWidth
import Mathlib.Tactic.Linarith

/-! Corollary 4.1. Copy the readable label to all sites in the support
and use the direct sum law there. The lower estimate is for a whole
class of nonzero pieces with a common lower bound. -/
noncomputable section
namespace AtgCheck.Readable
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical
open Filter Finset
variable {K S X A J I C : Type} [Field K]

variable [Fintype J] [Nonempty J]

lemma bit_le {r s : ℝ} (h : (2:ℝ)^r ≤ 2^s) : r ≤ s :=
  le_of_not_gt (fun u => (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) u).not_ge h)

lemma soft_lower (width val mass d : ℝ) (pieces : J → ℝ) (hw : 0 ≤ width)
    (hm : 0 ≤ mass) (le : mass ≤ (2:ℝ)^val)
    (e : SoftEq width mass pieces) (lower : ∀ j, (2:ℝ)^d ≤ pieces j) :
    d + width * bits J ≤ val := by
  unfold SoftEq at e
  split at e
  next pos =>
    apply bit_le
    apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) (inv_pos.mpr pos)).mp
    calc
      _ = ∑ _ : J, ((2:ℝ)^d)^width⁻¹ := by
        rw [← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)),add_mul,
           show width * bits J * width⁻¹ = bits J by field_simp,
           Real.rpow_add (by norm_num),rpow_bits,Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)),
           sum_const,card_univ,nsmul_eq_mul,mul_comm]
      _ ≤ ∑ j, (pieces j)^width⁻¹ :=
        sum_le_sum (fun j _ => Real.rpow_le_rpow (by positivity) (lower j) (by positivity))
      _ ≤ _ := e.ge.trans (Real.rpow_le_rpow hm le (by positivity))
  next neg =>
    rw [le_antisymm (not_lt.mp neg) hw,zero_mul,add_zero]
    exact bit_le ((lower Classical.ofNonempty).trans (((e _).mp le).2 _))

variable [Finite X] [Finite I] [Nonempty I]

def piece (t : J → X → K) (_g : I → S) (j : J) : X × (I → J) → K :=
  tmul (t j) (fun y => if y = fun _ => j then 1 else 0)

omit [Fintype J] [Nonempty J] [Finite X] [Finite I] [Nonempty I] in
lemma readers (L : Layout S X) (t : J → X → K) (g : I → S) (i : I) :
    Reads (L.prod (Layout.shared g J)) (piece t g) (g i) := by
  intro j k x y hx hy rel
  have same {l} {z} (h : piece t g l z ≠ 0) : z.2 = fun _ => l := by
    by_contra bad
    simp [piece,bad] at h
  have e := rel.2 i rfl
  rw [same hx,same hy] at e
  exact e

omit [Nonempty J] [Nonempty I] in
lemma recover (L : Layout S X) (t : J → X → K) (g : I → S) (j : J) :
    (Raw.of (L.prod (Layout.shared g J)) (piece t g j)).obj.Res (Raw.of L (t j)).obj := by
  let m (x : X) : X × (I → J) := (x,fun _ => j)
  have localMap : L.Local (L.prod (Layout.shared g J)) m := fun _ _ _ h => ⟨h,fun _ _ => rfl⟩
  exact Obj.res_obj.mpr (by
    have h := Layout.res_pull (piece t g j) localMap
    rw [show (fun y => piece t g j (m y)) = t j by funext y; simp [piece,m]] at h
    exact h)

omit [Fintype J] [Nonempty J] [Finite X] [Finite I] [Nonempty I] in
lemma support (L : Layout S X) (g : I → S) (h : L.supp ⊆ Set.range g) :
    (L.prod (Layout.shared g J)).supp ⊆ Set.range g := by
  refine (L.supp_prod _).trans (Set.union_subset h ?_)
  rintro s ⟨x,y,ne⟩
  by_contra bad
  exact ne (fun i e => False.elim (bad ⟨i,e.symm⟩))

theorem stamped (p : Price K S) (L : Layout S X) (t : J → X → K) (g : I → S)
    (h : L.supp ⊆ Set.range g) (live : ∀ j, t j ≠ 0)
    (d : ℝ) (lo : ∀ j, d ≤ p (Raw.of L (t j)).obj) :
    d + p.width g * bits J ≤ p (stamp L t g).obj := by
  have shape := Full.direct p _ (piece t g) g (support L g h) (readers L t g)
  refine soft_lower _ _ _ d _ (p.width_nonneg g) (p.nonneg_ρ _) ?_ shape ?_
  · change p.ρ (stamp L t g).obj ≤ _
    by_cases z : (stamp L t g).obj = 0
    · rw [z,p.ρ_zero]
      positivity
    rw [p.ρ_of z]
  intro j
  have le := p.ρ_res (recover L t g j)
  rw [p.ρ_of (Raw.obj_ne.mpr (live j))] at le
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (lo j)).trans le

variable [Infinite K] [Finite A] [Nonempty A]

omit [Finite I] [Nonempty I] in
theorem common (p : Price K S) (L : Layout S X) (t : J → X → K) (a : A → S)
    (read : ∀ i, Reads L t (a i)) (live : ∀ j, t j ≠ 0)
    (d : ℝ) (lo : ∀ j, d ≤ p (Raw.of L (t j)).obj) :
    d + p.width a * bits J ≤ p (Raw.of L (∑ j, t j)).obj := by
  let : Finite L.supp := L.finite_supp.to_subtype
  let g := Sum.elim a (Subtype.val : L.supp → S)
  have supp : L.supp ⊆ Set.range g := fun x h => ⟨.inr ⟨x,h⟩,rfl⟩
  have w : p.width (Sum.elim a g) ≤ p.width g := by
    apply p.width_mono
    rintro _ ⟨i,rfl⟩
    rcases i with i|i
    · exact ⟨.inl i,rfl⟩
    exact ⟨i,rfl⟩
  let := LabelCopyBound.holds
  have z := (stamped p L t g supp live d lo).trans (LabelCopyBound.copy p L t a g read)
  linarith only [z,mul_le_mul_of_nonneg_right w (bits_nonneg J)]

end AtgCheck.Readable
