import AtgCheck.FeedbackMatchingCount

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

namespace Concentrator
open Equiv

/-! Ninety-six perfect matchings suffice simultaneously for every
pair of large selections. The proof checks 4·7^12 < 8^12 over ℕ. -/

abbrev Advice (n : ℕ) := Fin 96 → Match n

def cutoff (n : ℕ) := (n+7)/8

variable {n k : ℕ}

def failures (s t : Vertices n) : Finset (Advice n) :=
  Fintype.piFinset (fun _ => bad s t)

def forbidden (n k : ℕ) : Finset (Advice n) :=
  (univ.powersetCard k).biUnion fun s => (univ.powersetCard k).biUnion (failures s)

lemma count {s t : Vertices n} (hs : s.card = k) (ht : t.card = k) (hk : n ≤ 8*k) :
    8^(k*96)*(failures s t).card ≤ 7^(k*96)*Fintype.card (Advice n) := by
  have h := Nat.pow_le_pow_left (probability s hs ht hk) 96
  rw [mul_pow,mul_pow] at h
  simp only [failures,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,
    Advice,Fintype.card_fun,pow_mul]
  exact h

lemma bound (hk : n ≤ 8*k) :
    8^(k*96)*(forbidden n k).card ≤ 4^n*(7^(k*96)*Fintype.card (Advice n)) := by
  apply (Nat.mul_le_mul_left _ (card_biUnion_le ..)).trans
  rw [mul_sum]
  have e : 4^n = 2^n*2^n := by rw [←mul_pow];rfl
  rw [e,mul_assoc]
  apply le_trans (sum_le_card_nsmul _ _ (2^n*(7^(k*96)*Fintype.card (Advice n))) ?_)
  · simp only [smul_eq_mul,card_powersetCard, card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.choose_le_two_pow ..)
  intro s hs
  apply (Nat.mul_le_mul_left _ (card_biUnion_le ..)).trans
  rw [mul_sum]
  apply le_trans (sum_le_card_nsmul _ _ (7^(k*96)*Fintype.card (Advice n)) ?_)
  · simp only [smul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.choose_le_two_pow ..)
  exact fun _ ht => count (mem_powersetCard.mp hs).2 (mem_powersetCard.mp ht).2 hk

lemma ratio (hn : 0 < n) (hk : n ≤ 8*k) : 4^n*7^(k*96) < 8^(k*96) := by
  have a : 4^n*7^(12*n) < 8^(12*n) := by
    rw [pow_mul,pow_mul,←mul_pow]
    exact Nat.pow_lt_pow_left (by decide) hn.ne'
  have h : k*96 = 12*n+(k*96-12*n) := by omega
  rw [h,pow_add,pow_add,←mul_assoc]
  exact Nat.mul_lt_mul_of_lt_of_le a (Nat.pow_le_pow_left (by decide) _) (by positivity)

def edge (g : Advice n) (i j : Fin n) := ∃ l, g l i = j

def Hits (g : Advice n) :=
  ∀ s t : Vertices n, cutoff n ≤ s.card → cutoff n ≤ t.card →
    ∃ i ∈ s, ∃ j ∈ t, edge g i j

lemma avoids {g : Advice n} (h : g ∉ forbidden n (cutoff n)) : Hits g := by
  intro s t hs ht
  obtain ⟨s',_,sub,cs⟩ := exists_subsuperset_card_eq (empty_subset s)
    (by simp : (∅ : Vertices n).card ≤ cutoff n) hs
  obtain ⟨t',_,sub',ct⟩ := exists_subsuperset_card_eq (empty_subset t)
    (by simp : (∅ : Vertices n).card ≤ cutoff n) ht
  by_contra! no
  apply h
  refine mem_biUnion.mpr ⟨s',mem_powersetCard.mpr ⟨subset_univ _,cs⟩,
    mem_biUnion.mpr ⟨t',mem_powersetCard.mpr ⟨subset_univ _,ct⟩,?_⟩⟩
  apply Fintype.mem_piFinset.mpr
  intro b
  exact mem_filter.mpr ⟨mem_univ _,fun i hi e =>
    no i (sub hi) _ (sub' e) ⟨b,rfl⟩⟩

theorem exists_advice (hn : 0 < n) : ∃ g : Advice n, Hits g := by
  have k : n ≤ 8*cutoff n := by unfold cutoff;omega
  have lt : (forbidden n (cutoff n)).card < Fintype.card (Advice n) := by
    apply Nat.lt_of_mul_lt_mul_left
    apply (bound k).trans_lt
    rw [←mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (ratio hn k) Fintype.card_pos
  obtain ⟨g,_,h⟩ := exists_mem_notMem_of_card_lt_card
    (t:=univ) (by simpa using lt : (forbidden n (cutoff n)).card < (univ : Finset (Advice n)).card)
  exact ⟨g,avoids h⟩

theorem degrees (g : Advice n) : Compact.Bounded (edge g) 96 := by
  constructor
  · intro i
    apply le_trans _ (show (univ.image (fun l => g l i)).card ≤ 96 from
      card_image_le.trans (by simp))
    exact card_le_card (fun j h => by
      obtain ⟨l,e⟩ := (mem_filter.mp h).2
      exact mem_image.mpr ⟨l,mem_univ _,e⟩)
  intro j
  apply le_trans _ (show (univ.image (fun l => (g l).symm j)).card ≤ 96 from
    card_image_le.trans (by simp))
  exact card_le_card (fun i h => by
    obtain ⟨l,e⟩ := (mem_filter.mp h).2
    exact mem_image.mpr ⟨l,mem_univ _,(g l).symm_apply_eq.mpr e.symm⟩)

end Concentrator
end AtgCheck.Feedback
