import AtgCheck.ProbeControl

/-! Fixed subdivision for the dyadic label lengths used in Section 12. All splits are exact. The total includes the entire central stage and both surrounding lists at each level. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

variable {G B Y R S J L H : Type} {n N D K W q : ℕ}

namespace Ribbon
variable {t : ℕ} [NeZero D] [Fintype G] [Fintype I]

def moves (q : ℕ) := 2*q+1

def cost : ℕ → ℕ
  | 0 => 1
  | q+1 => 8+4*cost q

def span (D t q : ℕ) := t*D^(q+9)
def ceiling (D t q : ℕ) := 4^q*t*space D

structure Compiled (G I : Type) [Fintype G] [Fintype I] (D t q : ℕ) where
  fixed : Ribbon (G × I)
  route : Strategy D → fixed.Control (moves q)
  width : fixed.Balanced (space D) (ceiling D t q)
  total : fixed.bus = cost q * Fintype.card (G × I)

def central (size : Fintype.card I = span D t 0) (ht : 0 < t) :
    Compiled G I D t 0 where
  fixed := stage G I
  route _ := by
    intro n f g a b e
    exact Classical.choice (one G I a b e)
  width := by
    intro _
    change space D ≤ Fintype.card I ∧ Fintype.card I ≤ ceiling D t 0
    rw [size]
    unfold span ceiling space
    simp only [pow_zero,one_mul,Nat.zero_add]
    exact ⟨Nat.le_mul_of_pos_left _ ht,le_rfl⟩
  total := by rw [stage_bus,cost,one_mul]

abbrev Level (D t q : ℕ) := Fin (t*D^(q+1))


lemma pieces (D t q : ℕ) :
    Fintype.card (Level D t q × Fin (space D)) = span D t (q+1) := by
  change Fintype.card (Fin _ × Fin _) = _
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  simp only [span,space,pow_add,mul_assoc]

lemma next (D t q : ℕ) :
    Fintype.card (Level D t q × Fin (quota D)) = span D (4*t) q := by
  change Fintype.card (Fin _ × Fin _) = _
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  unfold span quota
  rw [pow_succ,pow_add]
  ring

omit [NeZero D] in
lemma next_bus (size : Fintype.card I = span D t (q+1)) :
    Fintype.card ((G × Fin D) × Level D t q × Fin (quota D)) =
      4*Fintype.card (G × I) := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,next,Fintype.card_prod,size]
  unfold span
  rw [show q+1+9=q+9+1 by omega,pow_succ]
  ring

omit [NeZero D] in
lemma outer_bus (size : Fintype.card I = span D t (q+1)) :
    Fintype.card (G × Level D t q) * Fintype.card (Pad D) =
      4*Fintype.card (G × I) := by
  rw [width,Fintype.card_prod,Fintype.card_prod,size,← pieces,Fintype.card_prod]
  simp only [Level,Fintype.card_fin]
  ring

def expand (size : Fintype.card I = span D t (q+1)) (ht : 0 < t)
    (c : Compiled (G × Fin D) (Level D t q × Fin (quota D)) D (4*t) q) :
    Compiled G I D t (q+1) := by
  let e := Fintype.equivOfCardEq (size.trans (pieces D t q).symm)
  refine ⟨c.fixed.wrap (initial G e) (swap G (Level D t q) D),?_,?_,?_⟩
  · intro p
    rw [show moves (q+1) = moves q + 2 by unfold moves;omega]
    exact c.fixed.lift e (show 0 < moves q by unfold moves;omega) p (c.route p)
  · apply wrap_balanced
    · rw [show ceiling D t (q+1)=ceiling D (4*t) q by unfold ceiling;rw [pow_succ];ring]
      exact c.width
    · rw [width]
      omega
    · rw [width]
      unfold ceiling
      rw [pow_succ]
      apply Nat.mul_le_mul_right
      exact le_trans (Nat.le_mul_of_pos_left 4 (by positivity)) (Nat.le_mul_of_pos_right _ ht)
  · rw [wrap_bus,c.total,next_bus size,outer_bus size,cost]
    ring

def compile (G I : Type) [Fintype G] [Fintype I] (D : ℕ) [NeZero D] (q t : ℕ)
    (size : Fintype.card I = span D t q) (ht : 0 < t) :
    Compiled G I D t q := by
  induction q generalizing G I t with
  | zero => exact central size ht
  | succ q ih => exact expand size ht (ih _ _ (4*t) (next D t q) (by positivity))

end Ribbon

end AtgCheck.Probe
