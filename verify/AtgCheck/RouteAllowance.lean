import AtgCheck.RouteChannel

/-! The union bound on exceptional full-memory columns. This works
uniformly over all values of the controls, even though two controls
may give different masks or different carry thresholds. -/
noncomputable section
namespace AtgCheck.Route
open scoped Classical
open Finset Radix Event
variable {I M A X V : Type} {D : I → Radix}
variable {s y : ℝ} {P L J a e : ℕ}

namespace Radix.Instruction
variable {C : Radix} (r : Instruction C)

def exceptions := univ.filter fun x => ¬ r.good x

lemma num_bad (h : Chosen P L C) :
    r.exceptions.card * L ≤ 40*(1+r.count.natAbs) * C.order := by
  rcases r with ⟨m,u,l⟩
  cases m with
  | idle => simp [exceptions,good]
  | read =>
    have b := h.read u l
    rw [Fintype.card_subtype] at b
    exact b
  | reset =>
    have b := h.reset u
    rw [Fintype.card_subtype] at b
    have eq : (Instruction.mk .reset u l).exceptions = univ.filter (ambiguous u) := by
      ext x
      simp [exceptions,good]
    rw [eq]
    exact b.trans (Nat.le_mul_of_pos_left _ (by positivity))

lemma relative_count (h : Chosen P (J^radices a e) C)
    (hj : (3:ℝ) ≤ J) (hs : 1 ≤ s) (polynomial : s ≤ (J:ℝ)^e)
    (size : y ≤ (J:ℝ)^a) (ny : 0 ≤ y)
    (short : (r.count.natAbs:ℝ) ≤ s^5+2) :
    (r.exceptions.card : ℝ) * y ≤ C.order * (s^3000)⁻¹ := by
  have j : 0 < J := by exact_mod_cast (by linarith : (0:ℝ) < J)
  have n := (Nat.cast_le (α:=ℝ)).mpr (r.num_bad h)
  push_cast at n
  apply Radix.relative (by linarith) (L:=J^radices a e) (by positivity) ny
    _ (power_bound hj hs polynomial size ny short)
  simpa only [Nat.cast_pow] using n

end Radix.Instruction

namespace Trial
variable [Fintype I] (r : Trial D)

def Sparse (s : ℝ) : Prop := ∀ i,
  ((r i).exceptions.card : ℝ) * Fintype.card I ≤ (D i).order * (s^3000)⁻¹

lemma chosen (h : ∀ i, Chosen P (J^radices a e) (D i))
    (hj : (3:ℝ) ≤ J) (hs : 1 ≤ s) (polynomial : s ≤ (J:ℝ)^e)
    (size : (Fintype.card I:ℝ) ≤ (J:ℝ)^a)
    (short : ∀ i, ((r i).count.natAbs:ℝ) ≤ s^5+2) : r.Sparse s :=
  fun i => (r i).relative_count (h i) hj hs polynomial size (by positivity) (short i)

def missed (x : Digits D) (i : I) : ℝ := if ¬(r i).good (x i) then 1 else 0

variable {r}

lemma Sparse.coordinate (sparse : r.Sparse s) (i : I) :
    (∑ x, r.missed x i) * Fintype.card I ≤ allowance (Digits D) s := by
  let rest := (j : {j : I // j ≠ i}) → (D j).Label
  let e : Digits D ≃ (D i).Label × rest := Equiv.piSplitAt i fun j => (D j).Label
  let p : (D i).Label → Prop := fun u => ¬(r i).good u
  have eq : (∑ x, r.missed x i) =
      ∑ a : (D i).Label × rest, if p a.1 then (1 : ℝ) else 0 :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [eq,Fintype.sum_prod_type,sum_comm]
  change (∑ _ : rest, ∑ u : (D i).Label, if p u then (1:ℝ) else 0) * (Fintype.card I:ℝ) ≤ _
  rw [sum_const,card_univ,nsmul_eq_mul,Finset.sum_boole]
  have total : Fintype.card (Digits D) = (D i).order * Fintype.card rest := by
    rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    rfl
  unfold allowance
  rw [total,Nat.cast_mul]
  change Fintype.card rest * (((r i).exceptions.card:ℝ)) * Fintype.card I ≤ _
  linarith only [mul_le_mul_of_nonneg_left (sparse i)
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card rest))]

lemma Sparse.total (sparse : r.Sparse s) :
    (∑ x, if ¬r.good x then (1:ℝ) else 0) ≤ allowance (Digits D) s := by
  have hit (x) : (if ¬r.good x then (1:ℝ) else 0) ≤ ∑ i, r.missed x i := by
    have nn (i : I) (_ : i ∈ univ) : 0 ≤ r.missed x i := by unfold missed;split <;> norm_num
    split
    next bad =>
      obtain ⟨i,h⟩ := not_forall.mp bad
      have m : r.missed x i = 1 := if_pos h
      exact m.ge.trans (single_le_sum nn (mem_univ i))
    exact sum_nonneg nn
  apply (sum_le_sum (s:=univ) (fun x _ => hit x)).trans
  rw [sum_comm]
  cases isEmpty_or_nonempty I
  · rw [sum_of_isEmpty]
    unfold allowance
    positivity
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr Fintype.card_pos : (0:ℝ) < Fintype.card I)
  rw [Finset.sum_mul]
  exact (sum_le_sum fun i _ => sparse.coordinate i).trans_eq (by simp [mul_comm])

end Trial

namespace Channel
variable [Fintype M] [Fintype I] [Fintype A]
variable (F : Channel D A) (E : Decomposition D M A)

def errors := univ.filter (F.bad E)

theorem size (h : ∀ a, (F.trial a).Sparse s) :
    (↑(F.errors E).card : ℝ) ≤ allowance M s := by
  rw [errors,← Finset.sum_boole,allowance,Fintype.card_congr E,Fintype.card_prod,Nat.cast_mul]
  let f (x : Digits D × A) : ℝ := if ¬ (F.trial x.2).good x.1 then 1 else 0
  have eq : (∑ x, if F.bad E x then (1:ℝ) else 0) = ∑ u, f u :=
    Fintype.sum_equiv E _ _ (fun _ => by unfold f bad;congr 1)
  rw [eq,Fintype.sum_prod_type,sum_comm]
  apply (sum_le_sum (fun a _ => (h a).total)).trans_eq
  simp [allowance]
  ring

end Channel
end AtgCheck.Route
