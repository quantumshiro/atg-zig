import AtgCheck.S16Framework

/-! Products with a bounded number of exceptional factors. These
formulas include both truncations of Theorem 16.4. -/
noncomputable section
namespace AtgCheck.Transfer.Power
open OAI.NumberTheory.Transcendence Tensor TensorRate TensorRate.Copy
open scoped Classical
open Finset
variable {I K : Type} {t k : ℕ} {A e : ℝ}

def small (t k : ℕ) := (univ : Finset (Fin t)).powerset.filter fun s => s.card ≤ k

abbrev Mask (t k : ℕ) := ↥(small t k)

@[simp] theorem member (s : Finset (Fin t)) : s ∈ small t k ↔ s.card ≤ k := by
  simp [small]

instance hasMask (t k : ℕ) : Nonempty (Mask t k) := ⟨⟨∅,by simp⟩⟩

lemma count (t k : ℕ) : (small t k).card ≤ 2^t :=
  (Finset.card_filter_le _ _).trans_eq (by simp)

section Ring
variable [CommRing K]

def term (x y : Fin t → I → K) (s : Finset (Fin t)) :=
  tensor (fun i => if i ∈ s then y i else x i)

def truncate (k : ℕ) (x y : Fin t → I → K) := ∑ s ∈ small t k, term x y s

theorem expand (x y : Fin t → I → K) :
    tensor (x+y) = ∑ s ∈ (univ : Finset (Fin t)).powerset, term x y s := by
  funext i
  simp only [tensor,Pi.add_apply,Finset.sum_apply,term,ite_apply]
  rw [show (∏ j, (x j (i j) + y j (i j))) = ∏ j, (y j (i j) + x j (i j))
    from prod_congr rfl (fun j _ => add_comm _ _),prod_add]
  exact sum_congr rfl fun s _ => by
    rw [prod_ite,filter_not,filter_mem_eq_inter,univ_inter]

theorem discard (k : ℕ) (x y : Fin t → I → K) :
    tensor (x+y) - truncate k x y =
      ∑ s ∈ (univ : Finset (Fin t)).powerset \ small t k, term x y s := by
  rw [expand,truncate,sub_eq_iff_eq_add]
  exact (sum_sdiff (filter_subset _ _)).symm

def corrected (t k : ℕ) (x y : I → K) : Entries I t → K :=
  truncate k (fun _ => x) (fun _ => y-x)

theorem plain (t k : ℕ) (x : I → K) :
    corrected t k x x = tensor (fun _ : Fin t => x) := by
  rw [corrected,truncate,Finset.sum_eq_single ∅]
  · simp [term]
  · intro s _ ne
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ne
    funext z
    exact prod_eq_zero (mem_univ i) (by simp [hi])
  exact fun h => False.elim (h (by simp))

theorem map {F : Type} [CommRing F] (σ : K →+* F) (t k : ℕ) (x y : I → K)
    (z : Entries I t) :
    σ (corrected t k x y z) = corrected t k (σ ∘ x) (σ ∘ y) z := by
  simp [corrected,truncate,term,tensor,Finset.sum_apply,ite_apply,apply_ite σ]

end Ring

section Frobenius
variable [Fintype I]

omit [Fintype I] in
lemma prod_bound {u : Fin t → I → ℂ} {s : Finset (Fin t)} (h : ∀ i, fro (u i) ≤ A) :
    ∏ i ∈ s, fro (u i) ≤ A^s.card :=
  (prod_le_prod (fun _ _ => fro_nonneg _) (fun i _ => h i)).trans_eq (prod_const _)

theorem split_norm (x y : Fin t → I → ℂ) (s : Finset (Fin t)) :
    fro (term x y s) = (∏ i ∈ s, fro (y i)) * ∏ i ∈ univ \ s, fro (x i) := by
  change fro (tpi (fun i => if i ∈ s then y i else x i)) = _
  rw [fro_pi]
  simp only [apply_ite fro,prod_ite,filter_not,filter_mem_eq_inter,univ_inter]

theorem tail (k : ℕ) {x y : Fin t → I → ℂ} (ha : 1 ≤ A)
    (hx : ∀ i, fro (x i) ≤ A) (hy : ∀ i, fro (y i) ≤ e)
    (he : 0 ≤ e) (hp : e ≤ 1) :
    fro (tensor (x+y) - truncate k x y) ≤ 2^t * (e^(k+1) * A^t) := by
  rw [discard]
  let d := (univ : Finset (Fin t)).powerset \ small t k
  have le (s : Finset (Fin t)) (hs : s ∈ d) : fro (term x y s) ≤ e^(k+1)*A^t := by
    have ne := (mem_sdiff.mp hs).2
    rw [member] at ne
    rw [split_norm]
    apply (mul_le_mul (prod_bound hy) (prod_bound hx)
      (prod_nonneg fun _ _ => fro_nonneg _) (by positivity)).trans
    exact mul_le_mul (pow_le_pow_of_le_one he hp (by omega))
      (pow_le_pow_right₀ ha (by simpa using card_le_univ (univ \ s))) (by positivity) (by positivity)
  have sz : d.card ≤ 2^t := (card_le_card sdiff_subset).trans_eq (by simp)
  apply (fro_sum ..).trans
  apply (sum_le_sum le).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast sz) (by positivity)

lemma global {x y : I → ℂ} (t k : ℕ) (hx : fro x ≤ A) (hy : fro (y-x) ≤ A) :
    fro (corrected t k x y) ≤ 2^t*A^t := by
  have a := (fro_nonneg _).trans hx
  have le (s : Finset (Fin t)) : fro (term (fun _ => x) (fun _ => y-x) s) ≤ A^t := by
    change fro (tpi (fun i => if i ∈ s then y-x else x)) ≤ _
    rw [fro_pi]
    have h (i) : fro (if i ∈ s then y-x else x) ≤ A := by split <;> assumption
    exact (prod_bound h).trans_eq (by simp)
  unfold corrected truncate
  apply (fro_sum ..).trans
  apply (sum_le_sum (fun s _ => le s)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count t k) (by positivity)


def base (s : Finset (Fin t)) (x y v : I → ℂ) (i : Fin t) : I → ℂ :=
  if i ∈ s then y-x else v

def residue (s : Finset (Fin t)) (x v : I → ℂ) (i : Fin t) : I → ℂ :=
  if i ∈ s then 0 else x-v

def selected (t k : ℕ) (x y v : I → ℂ) : Entries I t → ℂ :=
  ∑ s ∈ small t k, truncate k (base s x y v) (residue s x v)

theorem selected_tail (t k : ℕ) {x y v : I → ℂ} (ha : 1 ≤ A)
    (hy : fro (y-x) ≤ A) (hv : fro v ≤ A) (herr : fro (x-v) ≤ e)
    (he : 0 ≤ e) (hp : e ≤ 1) :
    fro (corrected t k x y - selected t k x y v) ≤ 2^t * (2^t * (e^(k+1)*A^t)) := by
  have le (s : Finset (Fin t)) : fro (term (fun _ => x) (fun _ => y-x) s -
      truncate k (base s x y v) (residue s x v)) ≤ 2^t * (e^(k+1)*A^t) := by
    have a (i) : fro (base s x y v i) ≤ A := by unfold base; split <;> assumption
    have b (i) : fro (residue s x v i) ≤ e := by
      unfold residue
      split
      · simpa [fro] using he
      exact herr
    have eq : (fun i => if i ∈ s then y-x else x) = base s x y v + residue s x v := by
      funext i
      by_cases h : i ∈ s <;> simp [base,residue,h]
    rw [term,eq]
    exact tail k ha a b he hp
  rw [corrected,truncate,selected,←sum_sub_distrib]
  apply (fro_sum ..).trans
  apply (sum_le_sum (fun s _ => le s)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count t k) (by positivity)

end Frobenius
end AtgCheck.Transfer.Power
