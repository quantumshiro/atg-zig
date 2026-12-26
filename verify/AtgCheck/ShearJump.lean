import AtgCheck.Elementary

/-! Conjugating a shear by a change of the spare coordinate adds an
arbitrary constant to one endpoint of a segment. The estimate is
independent of the size of the alphabet. -/
noncomputable section
namespace AtgCheck.Poincare
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Finset
open scoped BigOperators Classical
local instance : Laws := Laws.hwAssembled

variable {I G : Type} [AddCommGroup G] [Fintype I] [Fintype G]
  (p : Price ℚ (I → G)) {s : Finset I} {t : ℝ}

variable (bit : ∀ a : G, a+a = 0) {i j : I}

omit [Fintype I] [Fintype G] in
lemma masked (h : i ∈ s) (a : G) : mask s (Pi.single i a) = Pi.single i a := by
  ext k
  by_cases e : k=i <;> simp [mask,e,h]

omit [Fintype I] [Fintype G] in
lemma empty (h : i ∉ s) (a : G) : mask s (Pi.single i a) = 0 := by
  ext k
  by_cases e : k=i <;> simp [mask,e,h]

def step (i j : I) (y : Pair I G) : Pair I G := (y.1+Pi.single i (y.2 j),y.2)
def slide (z : I → G) (y : Pair I G) : Pair I G := (y.1,y.2+z)
def inc (z : I → G) (y : Pair I G) : Pair I G := (y.1+z,y.2)

include bit

omit [Fintype I] [Fintype G] in
lemma inv_step (i j : I) : Function.Involutive (step (G:=G) i j) := by
  intro y
  simp only [step,add_assoc,bin bit,add_zero]

omit [Fintype I] [Fintype G] in
lemma inv_slide (z : I → G) : Function.Involutive (slide z) := by
  intro y
  simp only [slide,add_assoc,bin bit,add_zero]

omit [Fintype I] [Fintype G] in
lemma inv_inc (z : I → G) : Function.Involutive (inc z) := by
  intro y
  simp only [inc,add_assoc,bin bit,add_zero]

lemma jump (hi : i ∈ s) (hj : j ∉ s) (ht : 0≤t) :
    change t (F p s) (step i j) ≤ R p j t := by
  have ne : i ≠ j := ne_of_mem_of_not_mem hi hj
  have endpoint (y : Pair I G) : y.2 + mask s (step i j y).1 =
      shear i j (y.2 + mask s y.1) := by
    simp only [step,shear,if_neg ne,mask_add,masked hi,Pi.add_apply,add_assoc]
    rw [show mask s y.1 j = 0 from if_neg hj,add_zero]
  let f := F p s
  have le (y : Pair I G) : t * |f y - f (step i j y)| ≤
      2*hop p (y.2+mask s y.1) (shear i j (y.2+mask s y.1)) +
      t^2*(f y + f (step i j y)) := by
    have h := perturb p y.2 (y.2+mask s y.1) y.2 (y.2+mask s (step i j y).1) ht
    rw [(square_hop p).self,zero_add] at h
    rw [← endpoint]
    exact h
  have e : (𝔼 y, f (step i j y)) = 𝔼 y, f y :=
    Fintype.expect_equiv (Function.Involutive.toPerm _ (inv_step bit i j)) _ _ fun _ => rfl
  have b := expect_le_expect (s:=univ) (fun y _ => le y)
  simp only [expect_add_distrib,← mul_expect,shift_move,e] at b
  rw [change,← mul_expect]
  apply b.trans
  have r := mul_le_mul_of_nonneg_left (remaining p bit s) (sq_nonneg t)
  change 2 * move p (shear i j) + t^2*(V p s+V p s) ≤ R p j t
  unfold R
  linarith [paid p i j,move_pos p (exch i j),deficit p bit,toll_pos p j]

omit bit in
lemma budget (j : I) (t : ℝ) : 2*loss p + t^2*W p ≤ R p j t := by
  unfold R
  linarith [toll_pos p j,mul_nonneg (sq_nonneg t) (axes p)]

lemma unit (ht : 0≤t) (h1 : t≤1) (i : I) (hj : j ∉ s) (a : G) :
    change t (F p s) (inc (Pi.single i a)) ≤ 6*R p j t := by
  by_cases hi : i ∈ s
  · let U := step (G:=G) i j
    let T := slide (Pi.single j a)
    have A : change t (F p s) U ≤ R p j t := jump p bit hi hj ht
    have B : change t (F p s) T ≤ 2*R p j t :=
      (disjoint p bit ht h1 (empty hj a)).trans (mul_le_mul_of_nonneg_left (budget p j t)
        (by norm_num))
    have tr : inc (Pi.single i a) = fun y => T (U (T (U y))) := by
      funext y
      simp only [T,U,inc,slide,step,Pi.add_apply,Pi.single_eq_same,Pi.single_add]
      rw [add_assoc y.2,bin bit,add_zero,add_assoc y.1,← add_assoc (Pi.single i _),bin bit,zero_add]
    have u : Function.Involutive U := inv_step bit i j
    have v : Function.Involutive T := inv_slide bit _
    rw [tr]
    refine (chain ht _ _ (fun y => T (U (T y))) u).trans ?_
    have g := chain ht (F p s) T (fun y => T (U y)) v
    have h := chain ht (F p s) U T u
    linarith
  have e (y : Pair I G) : F p s (inc (Pi.single i a) y) = F p s y := by
    simp only [F,inc,mask_add,empty hi,add_zero]
  have := pos p bit j t
  simp only [change,e,sub_self,abs_zero,mul_zero,Fintype.expect_const]
  positivity

end AtgCheck.Poincare
