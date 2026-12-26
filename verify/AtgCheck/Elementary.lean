import AtgCheck.SideMean

/-! Two reversible operations per coordinate. Swaps force the marginal
energies to agree. Shears will mix a segment through a spare coordinate. -/
noncomputable section
namespace AtgCheck.Poincare
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Finset
open scoped BigOperators Classical
local instance : Laws := Laws.hwAssembled

variable {I G : Type} [AddCommGroup G] [Fintype I] [Fintype G]
  (p : Price ℚ (I → G)) {s : Finset I} {t : ℝ}

def exch (i j : I) (x : I → G) : I → G := fun k => x (Equiv.swap i j k)
def shear (i j : I) (x : I → G) : I → G := if i=j then x else x + Pi.single i (x j)

omit [Fintype I] [Fintype G] [AddCommGroup G] in
lemma involutive (i j : I) : Function.Involutive (exch (G:=G) i j) := by
  intro x
  ext k
  simp [exch]

omit [Fintype I] [Fintype G] in
lemma reversible (bit : ∀ a : G, a+a=0) (i j : I) : Function.Involutive (shear (G:=G) i j) := by
  intro x
  by_cases h : i=j
  · simp [shear,h]
  simp [shear,h,Ne.symm h,add_assoc,bin bit]

def move {X : Type} [Fintype X] (p : Price ℚ X) (T : X → X) := 𝔼 x, hop p x (T x)
def toll (j : I) := ∑ i, (move p (exch i j) + move p (shear i j))
def R (j : I) (t : ℝ) := 2*loss p + 4*toll p j + 2*t^2*W p

lemma move_pos {X : Type} [Fintype X] (q : Price ℚ X) (T : X → X) : 0 ≤ move q T :=
  expect_nonneg fun _ _ => sq_nonneg _

lemma toll_pos (j : I) : 0 ≤ toll p j :=
  sum_nonneg fun _ _ => add_nonneg (move_pos ..) (move_pos ..)

lemma paid (i j : I) : move p (exch i j) + move p (shear i j) ≤ toll p j :=
  single_le_sum (f:=fun k => move p (exch k j)+move p (shear k j))
    (fun _ _ => add_nonneg (move_pos ..) (move_pos ..)) (mem_univ i)

lemma shift_move (s : Finset I) (T : (I → G) → (I → G)) :
    (𝔼 y : Pair I G, hop p (y.2+mask s y.1) (T (y.2+mask s y.1))) = move p T := by
  rw [pair]
  simp only [around (fun x => hop p x (T x)),Fintype.expect_const,move]

lemma src_move (T : (I → G) → (I → G)) :
    (𝔼 y : Pair I G, hop p y.2 (T y.2)) = move p T := by
  rw [pair]
  simp only [Fintype.expect_const,move]

lemma swap_mean (i j : I) :
    (𝔼 y : Pair I G, hop p (exch i j y.2) (exch i j (y.2+mask {i} y.1))) = V p {j} := by
  let u : Pair I G → Pair I G := fun y => (exch i j y.1,exch i j y.2)
  have inv : Function.Involutive u := fun y => Prod.ext (involutive i j y.1) (involutive i j y.2)
  refine Fintype.expect_equiv (Function.Involutive.toPerm u inv) _ (F p {j}) ?_
  intro y
  change _ = hop p (exch i j y.2) (exch i j y.2+mask {j} (exch i j y.1))
  congr 1
  ext l
  have e : Equiv.swap i j l = i ↔ l=j := by
    rw [← (Equiv.swap i j).injective.eq_iff (a:=l) (b:=j),Equiv.swap_apply_right]
  simp [exch,mask,e]

variable (bit : ∀ a : G, a+a = 0)
include bit

lemma pos (j : I) (t : ℝ) : 0 ≤ R p j t := by
  have := toll_pos p j
  have := deficit p bit
  have := axes p
  unfold R
  positivity

lemma same_axis (i j : I) (ht : 0≤t) :
    t * |V p {i} - V p {j}| ≤ R p j t := by
  let T := exch (G:=G) i j
  let g (y : Pair I G) := hop p (T y.2) (T (y.2+mask {i} y.1))
  have avg : (𝔼 y, g y) = V p {j} := swap_mean p i j
  have e (y : Pair I G) : t * |F p {i} y - g y| ≤
      2*(hop p y.2 (T y.2) + hop p (y.2+mask {i} y.1) (T (y.2+mask {i} y.1))) +
      t^2*(F p {i} y+g y) := perturb p _ _ _ _ ht
  have le := expect_le_expect (s:=univ) (fun y _ => e y)
  simp only [← mul_expect,expect_add_distrib,shift_move,src_move,avg] at le
  have r := abs_expect_le univ (fun y => F p {i} y - g y)
  rw [expect_sub_distrib,avg] at r
  apply (mul_le_mul_of_nonneg_left r ht).trans
  apply le.trans
  change 2*(move p (exch i j) + move p (exch i j)) + t^2*(V p {i}+V p {j}) ≤ R p j t
  have m := mul_le_mul_of_nonneg_left (add_le_add (remaining p bit {i}) (remaining p bit {j})) (sq_nonneg t)
  unfold R
  linarith [paid p i j,move_pos p (shear i j),deficit p bit]

end AtgCheck.Poincare
