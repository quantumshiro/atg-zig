import AtgCheck.WordLengths
import AtgCheck.ReadWords

/-! Corollary 4.1 on arbitrary spectral spaces. The block entropy
estimate applies to all probability vectors, with support restricted
only where the block itself vanishes. -/
noncomputable section
namespace AtgCheck.Readable
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical
open Filter Finset
variable {K S X A J I C : Type} [Field K]

variable [Fintype J] [Nonempty J] [Finite X] [Finite A] [Nonempty A]

omit [Nonempty J] in
lemma restrict_positive (w v : J → ℝ) (hw : ∀ j, 0 ≤ w j) :
    (∑ j : {j // 0 < w j}, w j * v j) = ∑ j, w j * v j := by
  have z : (∑ j : {j // ¬0 < w j}, w j * v j) = 0 := by
    apply sum_eq_zero
    intro j _
    rw [le_antisymm (not_lt.mp j.property) (hw j),zero_mul]
  simpa only [z,add_zero] using
    Fintype.sum_subtype_add_sum_subtype (fun j => 0 < w j) (fun j => w j * v j)

lemma block_values [Infinite K] (p : Price K S) (L : Layout S X) (t : J → X → K)
    (a : A → S) (read : ∀ i, Reads L t (a i))
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (live : ∀ j, 0 < w j → t j ≠ 0)
    (mass : ∑ j, w j = 1) :
    p.width a * (-(∑ j, w j * Real.logb 2 (w j))) +
      (∑ j, w j * p (Raw.of L (t j)).obj) ≤ p (Raw.of L (∑ j, t j)).obj := by
  let I := {j // 0 < w j}
  have total : (∑ j : I, w j) = 1 := by
    simpa only [mul_one,mass] using restrict_positive w (fun _ => 1) hw
  have : Nonempty I := by
    by_contra! empty
    simp at total
  let u (j : I) := t j
  have readable (i) : Reads L u (a i) :=
    subset_read (read i) (Subtype.val_injective : Function.Injective (Subtype.val : I → _))
  have e := word_entropy (fun j : I => p (Raw.of L (u j)).obj) (fun j => w j) (p.width a)
    (p (Raw.of L (∑ j, u j)).obj) (fun j => j.property) total (p.width_nonneg a)
    (fun f => type_cost p L u a readable (fun j => live _ j.property) f)
  have h := subsum p L t _ (read Classical.ofNonempty)
    (Subtype.val_injective : Function.Injective (Subtype.val : I → _))
  rw [← restrict_positive w (fun j => Real.logb 2 (w j)) hw,
      ← restrict_positive w (fun j => p (Raw.of L (t j)).obj) hw]
  exact e.trans h

/-- Both assertions of the OpenAI statement of Corollary 4.1. -/
theorem copy_law : CopyLaw := by
  intro K S X J A _ _ _ _ _ _ p L t a read
  let := LabelCopyBound.holds
  refine ⟨fun b => p.copy_cost L t a b read, ?_⟩
  intro w hw live mass
  obtain ⟨E,_,σ,_,_,q,hq⟩ := p.big
  have live' (j) (h : 0 < w j) : σ ∘ t j ≠ 0 := by
    intro bad
    exact live j h (funext fun x => σ.injective (by
      rw [Pi.zero_apply,map_zero]
      exact congrFun bad x))
  have b := block_values q L _ a (fun i => (read i).field σ) w hw live' mass
  have e (j : J) : q (Raw.of L (σ ∘ t j)).obj = p (Raw.of L (t j)).obj :=
    hq (Raw.of L (t j)).obj
  have z : q (Raw.of L (∑ j, σ ∘ t j)).obj = p (Raw.of L (∑ j, t j)).obj :=
    (congrArg q (base_sum σ L t).symm).trans (hq _)
  simp only [e,z,hq.width] at b
  exact b

end AtgCheck.Readable
