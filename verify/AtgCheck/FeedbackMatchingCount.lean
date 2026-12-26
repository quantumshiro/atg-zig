import AtgCheck.SparseMatching
import AtgCheck.FeedbackDiagonal

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

namespace Concentrator
open Equiv

/-! Count perfect matchings missing a prescribed rectangle. We double
count over all target subsets of the same size, with no independence
assumption between the edges of an individual permutation. -/

abbrev Vertices (n : ℕ) := Finset (Fin n)
abbrev Match (n : ℕ) := Perm (Fin n)

variable {n k : ℕ} (s : Vertices n) {t u : Vertices n}

def misses (s t : Vertices n) (p : Match n) := ∀ i ∈ s, p i ∉ t

def bad (s t : Vertices n) : Finset (Match n) := univ.filter (misses s t)

theorem symmetry (h : u.card = t.card) : (bad s t).card ≤ (bad s u).card := by
  let e : {i // i ∈ u} ≃ {i // i ∈ t} := Finset.equivOfCardEq h
  let q := e.extendSubtype
  apply card_le_card_of_injOn (fun p => p.trans q.symm)
  · intro p hp
    apply mem_filter.mpr
    refine ⟨mem_univ _,fun i hi h => (mem_filter.mp hp).2 i hi ?_⟩
    change q.symm (p i) ∈ u at h
    have k : q (q.symm (p i)) ∈ t := by
      rw [show q (q.symm (p i)) = _ from e.extendSubtype_apply_of_mem _ h]
      exact (e ⟨_,h⟩).2
    rwa [apply_symm_apply] at k
  intro p _ p' _ he
  exact Equiv.ext (fun i => q.symm.injective (DFunLike.congr_fun he i))

theorem filter_eq (p : Match n) :
    ((univ : Vertices n).powersetCard k).filter (fun t => misses s t p) =
    (univ \ s.image p).powersetCard k := by
  ext t
  rw [mem_filter,mem_powersetCard,mem_powersetCard]
  constructor
  · rintro ⟨⟨sub,size⟩,h⟩
    refine ⟨fun i hi => mem_sdiff.mpr ⟨sub hi,?_⟩,size⟩
    intro e
    obtain ⟨j,hj,rfl⟩ := mem_image.mp e
    exact h j hj hi
  rintro ⟨sub,size⟩
  exact ⟨⟨subset_univ _,size⟩,fun i hi e =>
    (mem_sdiff.mp (sub e)).2 (mem_image.mpr ⟨i,hi,rfl⟩)⟩

theorem rectangle (hs : s.card = k) (ht : t.card = k) :
    n.choose k * (bad s t).card ≤ Fintype.card (Match n) * (n-k).choose k := by
  let sets := (univ : Vertices n).powersetCard k
  have h (u : Vertices n) (hu : u ∈ sets) : (bad s t).card ≤ (bad s u).card :=
    symmetry s ((mem_powersetCard.mp hu).2.trans ht.symm)
  have count := sum_le_sum h
  rw [sum_const,smul_eq_mul,show sets.card = n.choose k by simp [sets]] at count
  apply count.trans
  have e (u : Vertices n) : (bad s u).card =
      ∑ p : Match n, if misses s u p then (1:ℕ) else 0 := by
    simp [bad]
  simp_rw [e]
  rw [sum_comm]
  have hit (p : Match n) :
      (∑ u ∈ sets, if misses s u p then (1:ℕ) else 0) = (n-k).choose k := by
    rw [sum_boole, filter_eq, card_powersetCard,card_sdiff_of_subset (subset_univ _),
      card_image_of_injective _ p.injective,hs,card_univ,Fintype.card_fin]
    rfl
  simp_rw [hit]
  rw [sum_const,card_univ,smul_eq_mul]

lemma choose_ratio {m : ℕ} (h : 8*m ≤ 7*n) (k : ℕ) :
    8^k*m.choose k ≤ 7^k*n.choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
    rw [mul_assoc,mul_assoc,Nat.choose_succ_right_eq,Nat.choose_succ_right_eq]
    rw [pow_succ,pow_succ]
    have u := Nat.mul_le_mul ih (show 8*(m-k) ≤ 7*(n-k) by omega)
    nlinarith only [u]

theorem probability (hs : s.card = k) (ht : t.card = k) (hk : n ≤ 8*k) :
    8^k*(bad s t).card ≤ 7^k*Fintype.card (Match n) := by
  have small : k ≤ n := hs ▸ (by simpa using card_le_univ s)
  have e := rectangle s hs ht
  apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos small)
  nlinarith only [Nat.mul_le_mul_left (8^k) e,
    Nat.mul_le_mul_left (Fintype.card (Match n))
      (choose_ratio (show 8*(n-k) ≤ 7*n by omega) k)]

end Concentrator
end AtgCheck.Feedback
