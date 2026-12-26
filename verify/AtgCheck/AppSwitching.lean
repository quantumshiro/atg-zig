import AtgCheck.AppRegions

/-! The pair zonotope. At a maximizing endpoint sum and for one
chosen input i we can replace every higher endpoint j by i in its
own pair. Ties are oriented away from i. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable {A B C D : Family K R E} {s t : Finset (Pos E)}

open scoped RealInnerProductSpace
open MeasureTheory
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (b : I → Pos E)

structure Switches (P : Finset (I × I)) (Q : Finset (Pos E)) : Prop where
  zonotope : Zonotope Q
  choose (i : I) (z : E) : ∃ q ∈ Q, top zonotope.ne z = pay q z ∧
    ∀ j, (i,j) ∈ P ∨ (j,i) ∈ P → pay (b i) z ≤ pay (b j) z → q + (b i - b j) ∈ Q

lemma switch_pair (a d i : I) (z : E) :
    ∃ q ∈ ({b a,b d} : Finset (Pos E)), top (insert_nonempty (b a) {b d}) z = pay q z ∧
    ∀ j, (i,j) = (a,d) ∨ (j,i) = (a,d) → pay (b i) z ≤ pay (b j) z →
      q + (b i - b j) ∈ ({b a,b d} : Finset (Pos E)) := by
  by_cases h : i = a ∧ pay (b a) z ≤ pay (b d) z
  · refine ⟨b d,by simp,(top_pair _ _ _).trans (max_eq_right h.2),?_⟩
    rintro j (e|e) _
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      simp [add_sub_cancel]
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    simp [h.1]
  by_cases g : pay (b d) z ≤ pay (b a) z
  · refine ⟨b a,by simp,(top_pair _ _ _).trans (max_eq_left g),?_⟩
    rintro j (e|e) u
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact (h ⟨rfl,u⟩).elim
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    simp [add_sub_cancel]
  refine ⟨b d,by simp,(top_pair _ _ _).trans (max_eq_right (le_of_not_ge g)),?_⟩
  rintro j (e|e) u
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact (h ⟨rfl,u⟩).elim
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact (g u).elim

lemma switches_exists (P : Finset (I × I)) : ∃ Q, Switches b P Q := by
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨{0},Zonotope.point 0,fun i z => ⟨0,by simp,top_point 0 z,?_⟩⟩
    simp
  | insert p P _ ih =>
    obtain ⟨a,d⟩ := p
    obtain ⟨Q,h⟩ := ih
    refine ⟨mink Q {b a,b d},h.zonotope.add (Zonotope.segment _ _),?_⟩
    intro i z
    obtain ⟨x,hx,e,t⟩ := h.choose i z
    obtain ⟨y,hy,f,u⟩ := switch_pair b a d i z
    refine ⟨x+y,mink_mem.mpr ⟨_,hx,_,hy,rfl⟩,?_,?_⟩
    · rw [top_mink h.zonotope.ne (insert_nonempty ..),e,f,pay_add]
    intro j g l
    by_cases r : (i,j) = (a,d) ∨ (j,i) = (a,d)
    · exact mink_mem.mpr ⟨_,hx,_,u _ r l,(add_assoc ..).symm⟩
    have c : (i,j) ∈ P ∨ (j,i) ∈ P := by
      simp only [mem_insert] at g; tauto
    exact mink_mem.mpr ⟨_,t _ c l,_,hy,add_right_comm ..⟩

variable [Fintype I] [LinearOrder I]

def edges (I : Type) [Fintype I] [LinearOrder I] :=
  univ.filter (fun p : I × I => p.1 < p.2)

lemma switch_all {Q : Finset (Pos E)} (h : Switches b (edges I) Q) (i : I) (z : E) :
    ∃ q ∈ Q, top h.zonotope.ne z = pay q z ∧
      ∀ j, pay (b i) z ≤ pay (b j) z → q + (b i - b j) ∈ Q := by
  obtain ⟨q,hq,e,t⟩ := h.choose i z
  refine ⟨q,hq,e,fun j hj => ?_⟩
  by_cases u : i = j
  · simp [u,hq]
  exact t j (by simpa [edges] using lt_or_gt_of_ne u) hj

end AtgCheck.Scored
