import AtgCheck.ShearJump

/-! Any translation of the pair variables can be decomposed into
coordinate changes, changes in the complementary subspace and reversal
of the two endpoints. -/
noncomputable section
namespace AtgCheck.Poincare
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Finset
open scoped BigOperators Classical
local instance : Laws := Laws.hwAssembled

variable {I G : Type} [AddCommGroup G] [Fintype I] [Fintype G]
  (p : Price ℚ (I → G)) {s : Finset I} {t : ℝ}

def rev (s : Finset I) (y : Pair I G) : Pair I G := (y.1,y.2+mask s y.1)

variable (bit : ∀ a : G, a+a = 0) {j : I}
include bit

lemma included (ht : 0≤t) (h1 : t≤1) (hj : j ∉ s) (u : I → G) :
    change t (F p s) (inc u) ≤ Fintype.card I * (6*R p j t) := by
  have partial_sum (z : Finset I) :
      change t (F p s) (inc (mask z u)) ≤ z.card * (6*R p j t) := by
    induction z using Finset.induction_on with
    | empty =>
      have eq : mask ∅ u = 0 := by ext; simp [mask]
      simp [eq,change,inc,F]
    | @insert i z hi ih =>
      have tr : inc (mask (insert i z) u) =
          fun y => inc (mask z u) (inc (Pi.single i (u i)) y) := by
        have e : mask (insert i z) u = Pi.single i (u i) + mask z u := by
          rw [← pieces,sum_insert hi,at_one,pieces]
        funext y
        simp [inc,e,add_assoc]
      rw [tr,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      refine (chain ht _ _ (inc (mask z u)) (inv_inc bit _)).trans ?_
      linarith [unit p bit ht h1 i hj (u i)]
  simpa only [entire,card_univ] using partial_sum univ

omit [Fintype G] [Fintype I] in
lemma rev_involutive (s : Finset I) : Function.Involutive (rev (G:=G) s) := by
  intro y
  simp only [rev,add_assoc,bin bit,add_zero]

lemma flip_cost (t : ℝ) (s : Finset I) : change t (F p s) (rev s) = 0 := by
  have eq (y : Pair I G) : F p s (rev s y) = F p s y := by
    simp only [rev,F,add_assoc,bin bit,add_zero]
    exact (square_hop p).comm _ _
  simp only [change,eq,sub_self,abs_zero,mul_zero,Fintype.expect_const]

lemma slide_cost (ht : 0≤t) (h1 : t≤1) (hj : j ∉ s) (u : I → G) :
    change t (F p s) (slide u) ≤ (12*Fintype.card I+2)*R p j t := by
  let A := inc u
  let B := rev (G:=G) s
  let C := slide (mask sᶜ u)
  have a : change t (F p s) A ≤ Fintype.card I * (6*R p j t) := included p bit ht h1 hj u
  have b : change t (F p s) B = 0 := flip_cost p bit t s
  have zero : mask s (mask sᶜ u) = 0 := by
    ext i
    by_cases hi : i ∈ s <;> simp [mask,hi]
  have c : change t (F p s) C ≤ 2*R p j t :=
    (disjoint p bit ht h1 zero).trans (mul_le_mul_of_nonneg_left (budget p j t) (by norm_num))
  have tr : slide u = fun y => C (A (B (A (B y)))) := by
    funext y
    simp only [A,B,C,inc,rev,slide,mask_add,add_assoc,bin bit,add_zero]
    rw [← add_assoc (mask s _),bin bit,zero_add,full]
  have ha : Function.Involutive A := inv_inc bit _
  have hb : Function.Involutive B := rev_involutive bit s
  rw [tr]
  apply (chain ht _ _ (fun y => C (A (B (A y)))) hb).trans
  have q := chain ht (F p s) A (fun y => C (A (B y))) ha
  have r := chain ht (F p s) B (fun y => C (A y)) hb
  have v := chain ht (F p s) A C ha
  linarith

theorem mixed (ht : 0≤t) (h1 : t≤1) (hj : j ∉ s) :
    (𝔼 y, t*|F p s y-V p s|) ≤ (18*Fintype.card I+2)*R p j t := by
  let f := fun y => t * F p s y
  have tr (a : Pair I G) :
      (𝔼 y, |f y - f (y+a)|) ≤ (18*Fintype.card I+2)*R p j t := by
    simp only [f,← mul_sub,abs_mul,abs_of_nonneg ht]
    change change t (F p s) (fun y => slide a.2 (inc a.1 y)) ≤ _
    apply (chain ht _ _ (slide a.2) (inv_inc bit _)).trans
    linarith [included p bit ht h1 hj a.1,slide_cost p bit ht h1 hj a.2]
  have h := scatter_le tr
  simpa only [scatter,f,V,← mul_expect,← mul_sub,abs_mul,abs_of_nonneg ht] using h

end AtgCheck.Poincare
