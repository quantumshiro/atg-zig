import AtgCheck.Mask

/-! Translating the base of a segment along complementary coordinates
has a small expected effect when the diagonal bound is almost sharp. -/
noncomputable section
namespace AtgCheck.Poincare
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Finset
open scoped BigOperators Classical
local instance : Laws := Laws.hwAssembled

variable {I G : Type} [AddCommGroup G] [Fintype I] [Fintype G]
  (p : Price ℚ (I → G)) {s : Finset I} {t : ℝ}

def change {A : Type} [Fintype A] (t : ℝ) (f : A → ℝ) (T : A → A) :=
  𝔼 x, t * |f x - f (T x)|

lemma chain {A : Type} [Fintype A] (ht : 0≤t) (f : A → ℝ) (T U : A → A)
    (inv : Function.Involutive T) :
    change t f (fun x => U (T x)) ≤ change t f T + change t f U := by
  have e := Fintype.expect_equiv (Function.Involutive.toPerm T inv)
    (fun x => t * |f (T x)-f (U (T x))|) (fun y => t * |f y-f (U y)|) (fun _ => rfl)
  unfold change
  rw [← e,← expect_add_distrib]
  refine expect_le_expect (fun x _ => ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le ..) ht

variable (bit : ∀ a : G, a+a = 0)
include bit

lemma rectangle (ht : 0≤t) (h1 : t≤1) (a b : I → G) :
    (𝔼 x, t * |hop p x (x+a) - hop p (x+b) (x+b+a)|) ≤
    2*(shift (hop p) a + shift (hop p) b - shift (hop p) (a+b)) +
      t^2 * shift (hop p) (a+b) := by
  have q (x : I → G) :
      t * |hop p x (x+a) - hop p (x+b) (x+b+a)| ≤
        hop p x (x+a) + hop p x (x+b) + hop p (x+a) (x+a+b) + hop p (x+b) (x+b+a)
        - (hop p x (x+(a+b)) + hop p (x+a) (x+a+(a+b))) +
        t^2 * (hop p x (x+(a+b)) + hop p (x+a) (x+a+(a+b))) / 2 := by
    have u := opposite p x (x+a) (x+b+a) (x+b) ht h1
    rw [(square_hop p).comm (x+b+a) (x+b),(square_hop p).comm (x+b+a) (x+a)] at u
    rw [show x+a+(a+b)=x+b by rw [add_assoc x a,← add_assoc a,bin bit,zero_add],
        show x+a+b=x+b+a by abel, show x+(a+b)=x+b+a by abel]
    exact u
  have r := expect_le_expect (s:=univ) (fun x _ => q x)
  simp only [expect_add_distrib,expect_sub_distrib,← mul_expect,← expect_div,
    around (fun x => hop p x (x+b)) a,around (fun x => hop p x (x+a)) b,
    around (fun x => hop p x (x+(a+b))) a] at r
  rw [← mul_expect]
  unfold shift
  linarith

def across (s : Finset I) (y : Pair I G) : Pair I G := (y.1,y.2+mask sᶜ y.1)

lemma side_mean (ht : 0≤t) (h1 : t≤1) (s : Finset I) :
    change t (F p s) (across s) ≤ 2*loss p + t^2*W p := by
  have r := expect_le_expect (s:=univ) (fun h _ =>
    rectangle p bit ht h1 (mask s h) (mask sᶜ h))
  simp only [full,expect_add_distrib,expect_sub_distrib,← mul_expect] at r
  rw [change,pair]
  simp only [← mul_expect]
  apply r.trans
  have e := total p bit s
  have d := mul_le_mul_of_nonneg_left (remaining p bit univ) (sq_nonneg t)
  unfold loss
  simp only [avg,entire] at e d ⊢
  linarith

lemma disjoint (ht : 0≤t) (h1 : t≤1) {u : I → G} (h : mask s u = 0) :
    change t (F p s) (fun y => (y.1,y.2+u)) ≤ 2*(2*loss p+t^2*W p) := by
  let f := F p s
  let g (y : Pair I G) := t*|f y - f (across s y)|
  have hu : mask sᶜ u = u := by simpa only [h,zero_add] using full s u
  have middle (y : Pair I G) : f (across s (y+(u,u))) = f (across s y) := by
    simp only [f,F,across,Prod.fst_add,Prod.snd_add,mask_add,h,hu,add_zero]
    rw [show y.2+u+(mask sᶜ y.1 + u)=y.2+mask sᶜ y.1 by
      rw [add_add_add_comm,bin bit,add_zero]]
  have le (y : Pair I G) : t*|f y - f (y.1,y.2+u)| ≤ g y + g (y+(u,u)) := by
    have e : f (y+(u,u)) = f (y.1,y.2+u) := by
      simp only [f,F,Prod.fst_add,Prod.snd_add,mask_add,h,add_zero]
    unfold g
    rw [middle,e,abs_sub_comm (f (y.1,y.2+u)),← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_sub_le ..) ht
  have r := expect_le_expect (s:=univ) (fun y _ => le y)
  rw [expect_add_distrib,around g] at r
  apply r.trans
  rw [two_mul]
  exact add_le_add (side_mean p bit ht h1 s) (side_mean p bit ht h1 s)

end AtgCheck.Poincare
