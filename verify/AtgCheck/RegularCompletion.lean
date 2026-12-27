import AtgCheck.RegularSlots

/-! Complete the ports by one cyclic rotation. The condition on the
two deficits at each vertex is also necessary for a loop-free
completion. Parallel arcs keep their distinct labels. -/
noncomputable section
namespace AtgCheck.Regular
open Finset
open scoped Classical

variable {n r : ℕ} (a b : Fin n → ℕ)

def offset := univ.sup fun i => after b i - first a i

theorem start (i : Fin n) : after b i ≤ first a i + offset a b := by
  have h : after b i - first a i ≤ offset a b :=
    Finset.le_sup (f:=fun j => after b j - first a j) (mem_univ i)
  omega

variable (ha : ∑ i, a i = r) (hb : ∑ i, b i = r)
  (ok : ∀ i, a i + b i ≤ r)

include ha hb ok in
theorem finish (i : Fin n) : after a i + offset a b ≤ r + first b i := by
  have u := (upper a i).trans_eq ha
  suffices offset a b ≤ r + first b i - after a i by omega
  unfold offset
  refine Finset.sup_le fun j _ => ?_
  have v := (upper b j).trans_eq hb
  rcases lt_trichotomy i j with e|rfl|e
  · have := before a e
    omega
  · have := ok i
    unfold after at *
    omega
  have := before b e
  omega

def connect := (order a ha).trans ((finRotate r ^ offset a b).trans (order b hb).symm)

include ok in
theorem distinct (p : Slot a) : p.1 ≠ (connect a b ha hb p).1 := by
  let q := connect a b ha hb p
  intro h
  change p.1 = q.1 at h
  have eq : rank b q = (rank a p + offset a b) % r := by
    have g : order b hb q = (finRotate r ^ offset a b) (order a ha p) :=
      (order b hb).apply_symm_apply _
    exact (congrArg Fin.val g).trans (rotated _ _)
  obtain ⟨lo,hi⟩ := interval a p
  obtain ⟨low,high⟩ := interval b q
  rw [← h] at low high
  have v := start a b p.1
  have u := finish a b ha hb ok p.1
  by_cases t : rank a p + offset a b < r
  · rw [Nat.mod_eq_of_lt t] at eq
    omega
  have lt : rank a p + offset a b - r < r := by
    have := (upper b p.1).trans_eq hb
    unfold after at this
    omega
  rw [Nat.mod_eq_sub_mod (le_of_not_gt t),Nat.mod_eq_of_lt lt] at eq
  omega

include hb in
theorem necessary (e : Slot a ≃ Slot b) (away : ∀ p, p.1 ≠ (e p).1) (i : Fin n) :
    a i + b i ≤ r := by
  let f : Fin (a i) ⊕ Fin (b i) → Slot b := Sum.elim (fun j => e ⟨i,j⟩) (fun j => ⟨i,j⟩)
  have h : Function.Injective f := by
    intro u v eq
    cases u with
    | inl x =>
      cases v with
      | inl y =>
        have z : (⟨i,x⟩ : Slot a) = ⟨i,y⟩ := e.injective eq
        simp at z
        cases z
        rfl
      | inr y => exact False.elim (away ⟨i,x⟩ (congrArg Sigma.fst eq).symm)
    | inr x =>
      cases v with
      | inl y => exact False.elim (away ⟨i,y⟩ (congrArg Sigma.fst eq))
      | inr y =>
        change (⟨i,x⟩ : Slot b) = ⟨i,y⟩ at eq
        simp at eq
        cases eq
        rfl
  have z := Fintype.card_le_of_injective f h
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at z
  exact z.trans_eq ((Fintype.card_congr (order b hb)).trans (Fintype.card_fin _))

include ha hb in
theorem feasible :
    (∃ e : Slot a ≃ Slot b, ∀ p, p.1 ≠ (e p).1) ↔ ∀ i, a i + b i ≤ r := by
  exact ⟨fun ⟨e,g⟩ => necessary a b hb e g,fun h =>
    ⟨connect a b ha hb,distinct a b ha hb h⟩⟩

end AtgCheck.Regular
