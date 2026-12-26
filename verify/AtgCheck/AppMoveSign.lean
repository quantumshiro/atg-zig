import AtgCheck.AppMoveMinor

/-! A color swap at the first pair only changes the crossing sign
between those two inputs. The sign is readable at their common site. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

abbrev Flags (n : ℕ) := Fin n → Bool

variable [LinearOrder I]

def move (i j : I) (s : Sheet I n) (d : Flags n) : Sheet I n :=
  fun l a => if d a then s (Equiv.swap i j l) a else s l a

variable {i j : I}

lemma move_away (s : Sheet I n) (d : Flags n) {l : I} (a : l ≠ i) (b : l ≠ j) :
    move i j s d l = s l := by
  ext z
  simp [move,Equiv.swap_apply_of_ne_of_ne a b]

lemma move_pair (i j : I) (s : Sheet I n) (d : Flags n) :
    move i j s d i + move i j s d j = s i + s j := by
  funext a
  cases h : d a <;> simp [move,h,add_comm]

lemma move_deg (i j : I) (s : Sheet I n) (d : Flags n) :
    degree (move i j s d) i + degree (move i j s d) j = degree s i + degree s j := by
  simp only [degree,hammingWeight,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  cases h : d a <;> simp [move,h,add_comm]

variable [Fintype I]

lemma first_pair [AddCommMonoid X] (f : I → X) (h : i ≠ j) :
    (∑ k, f k) = f i + f j + ∑ k ∈ (univ.erase i).erase j, f k := by
  rw [add_assoc,add_sum_erase _ _ (mem_erase.mpr ⟨h.symm,mem_univ j⟩),
    add_sum_erase _ _ (mem_univ i)]

lemma move_score {t : I → ℝ} (h : i ≠ j) (ht : t i = t j) (s : Sheet I n) (d : Flags n) :
    score t (degree (move i j s d)) = score t (degree s) := by
  rw [score,score,first_pair _ h,first_pair (fun k => t k * degree s k) h,
    ht,← mul_add,← mul_add,← Nat.cast_add,← Nat.cast_add,move_deg]
  congr 1
  exact sum_congr rfl fun l hl => by simp only [degree,move_away _ _
    (mem_erase.mp (mem_erase.mp hl).2).1 (mem_erase.mp hl).1]

lemma braid_front (h : Front i j) (s : Sheet I n) :
    braid s = cross (s i) (s j) +
      ((∑ k ∈ (univ.erase i).erase j, cross (s i + s j) (s k)) +
       (∑ l ∈ (univ.erase i).erase j, ∑ k with l < k, cross (s l) (s k))) := by
  have a : univ.filter (fun l => i < l) = univ.erase i := by
    ext l
    simp only [mem_filter,mem_univ,true_and,mem_erase,and_true]
    refine ⟨fun hl => hl.ne',fun e => ?_⟩
    by_cases b : l = j
    · exact b.symm ▸ h.lt
    exact h.lt.trans (h.rest l e b)
  have b : univ.filter (fun l => j < l) = (univ.erase i).erase j := by
    ext l
    simp only [mem_filter,mem_univ,true_and,mem_erase,and_true]
    exact ⟨fun hl => ⟨hl.ne',(h.lt.trans hl).ne'⟩,fun e => h.rest l e.2 e.1⟩
  rw [braid,upper,first_pair _ h.lt.ne,a,b,
    ← add_sum_erase _ (fun k => cross (s i) (s k))
      (mem_erase.mpr ⟨h.lt.ne',mem_univ j⟩)]
  simp only [ExteriorCost.cross_add_left,sum_add_distrib,add_assoc]

lemma move_sign (h : Front i j) (s : Sheet I n) (d : Flags n) :
    braid s = braid (move i j s d) +
      (cross (s i) (s j) + cross (move i j s d i) (move i j s d j)) := by
  have eq (l : I) (hl : l ∈ (univ.erase i).erase j) : move i j s d l = s l :=
    move_away _ _ (mem_erase.mp (mem_erase.mp hl).2).1 (mem_erase.mp hl).1
  have part (l) (hl : l ∈ (univ.erase i).erase j) (k) (hk : l < k) : move i j s d k = s k := by
    have t := (h.rest _ (mem_erase.mp (mem_erase.mp hl).2).1 (mem_erase.mp hl).1).trans hk
    exact move_away _ _ (h.lt.trans t).ne' t.ne'
  rw [braid_front h s,braid_front h (move i j s d),move_pair]
  have t : ∀ a b c : Bit, a + b = c + b + (a + c) := by
    intro x y z
    rw [add_comm z y,add_add_add_comm,ExteriorCost.bit_double,add_zero,add_comm]
  convert t _ _ _ using 2
  congr 2
  · exact sum_congr rfl fun l hl => by rw [eq l hl]
  exact sum_congr rfl fun l hl => sum_congr rfl fun k hk => by
    rw [eq l hl,part l hl k (mem_filter.mp hk).2]

end AtgCheck.Scored
