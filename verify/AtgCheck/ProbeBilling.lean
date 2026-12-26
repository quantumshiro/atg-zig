import AtgCheck.ProbeLookup

/-! A failed lookup is billed only to a block whose final mask covers at least half of its string. A single row and endpoint block can occur at most D⁷ times. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

namespace Masks
variable {D n r d g : ℕ}

open Ribbon Colors
variable {R B : Type} [Fintype R]

variable (F : Advice D n) (f : R → B) (u : R → Fin (space D)) (v : R → Fin (D^4))
  (c : R → Fin D)

def consistent (u : R → Fin (space D)) (v : R → Fin (D^4)) :=
  ∀ i j, v i = v j → (cut D (u i)).2 = (cut D (u j)).2

def occupied (f : R → B) (u : R → Fin (space D)) := Function.Injective (fun i => (f i,u i))

def paidRows (b : B) := crowded F.table (full f b c univ (quota D))
def billed := univ.filter fun i => v i ∈ paidRows F f c (f i)
def inBlock (b : B) := univ.filter fun i => f i = b

lemma row_count (match_ : occupied f u) (s : consistent u v) (b : B) (j : Fin (D^4)) :
    ((inBlock f b).filter fun i => v i = j).card ≤ D^7 := by
  refine le_trans (card_le_card_of_injOn (fun i => (cut D (u i)).1) (fun _ _ => mem_univ _) ?_)
    (by simp)
  intro i hi l hl e
  obtain ⟨a,m⟩ := mem_filter.mp hi
  obtain ⟨d,w⟩ := mem_filter.mp hl
  exact match_ (Prod.ext ((mem_filter.mp a).2.trans (mem_filter.mp d).2.symm)
    ((cut D).injective (Prod.ext e (s i l (m.trans w.symm)))))

lemma per_block (match_ : occupied f u) (s : consistent u v) (b : B) :
    ((billed F f v c).filter fun i => f i = b).card ≤ D*D^7 := by
  have k : 0 < quota D := by
    have : 0 < D := lt_of_le_of_lt (Nat.zero_le _) (F.few ∅ (by simp))
    unfold quota;positivity
  have t := (F.few _ (block (volume D) k (load match_) b c univ)).le
  have bound := sum_le_card_nsmul (paidRows F f c b) (fun j =>
    ((inBlock f b).filter fun i => v i = j).card) _ (fun j _ => row_count f u v match_ s b j)
  rw [sum_card_fiberwise_eq_card_filter,smul_eq_mul] at bound
  refine (card_le_card ?_).trans (bound.trans (Nat.mul_le_mul_right _ t))
  intro i hi
  obtain ⟨h,e⟩ := mem_filter.mp hi
  subst b
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,(mem_filter.mp h).2⟩

lemma all_blocks [Fintype B] (match_ : occupied f u) (s : consistent u v) :
    (billed F f v c).card ≤ Fintype.card B * (D*D^7) := by
  have h := sum_le_card_nsmul univ (fun b =>
    ((billed F f v c).filter fun i => f i = b).card) _ (fun b _ => per_block F f u v c match_ s b)
  rw [sum_card_fiberwise_eq_card_filter _ _ f,smul_eq_mul,card_univ] at h
  simpa using h

variable [LinearOrder R] (g : R → B)

def scans := univ.filter fun i =>
  ¬ (free (F.table (v i)) (veto f c (quota D) i) (veto g c (quota D) i)).Nonempty

lemma payable (i : R) (h : n ≤ (bits (F.table (v i)) (veto f c (quota D) i)).card) :
    i ∈ billed F f v c := by
  refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,h.trans (card_le_card ?_)⟩⟩
  exact fun _ r => mem_filter.mpr ⟨mem_univ _,final f c _ i (mem_filter.mp r).2⟩

lemma included : scans F f v c g ⊆ billed F f v c ∪ billed F g v c := by
  intro i h
  exact mem_union.mpr ((charge (mem_filter.mp h).2).imp
    (payable F f v c i) (payable F g v c i))

end Masks

end AtgCheck.Probe
