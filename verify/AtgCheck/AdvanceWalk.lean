import AtgCheck.Centers

/-! A word in the walk alphabet acts by a permutation. Its inverse
can be applied to the same word in the opposite direction. -/
noncomputable section
namespace AtgCheck.Poincare
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Finset
open scoped BigOperators Classical
local instance : Laws := Laws.hwAssembled

open OAI.NumberTheory.Transcendence Schanuel CAT
variable {X A Y : Type} [Fintype X] [Fintype A]

def stay (w : Walk X A) : Walk X (Bool × A) where
  edge a := if a.1 then w.edge a.2 else id
  rev a := by
    split
    · exact w.rev a.2
    · exact fun _ => rfl

abbrev Word (A : Type) (n : ℕ) := Fin n → A

def along (w : Walk X A) : (n : ℕ) → Word A n → Equiv.Perm X
  | 0, _ => Equiv.refl _
  | n+1, a => (Function.Involutive.toPerm _ (w.rev (a 0))).trans
    (along w n (fun i => a i.succ))

variable (w : Walk X A) (n : ℕ)

omit [Fintype X] in
lemma first_step (x : X) (f : X → ℝ) :
    (𝔼 a, f (along w (n+1) a x)) = 𝔼 b, 𝔼 a, f (along w n a (w.edge b x)) := by
  rw [← pair (fun a : A × Word A n => f (along w n a.2 (w.edge a.1 x)))]
  symm
  refine Fintype.expect_equiv (Fin.consEquiv (n:=n) (fun _ => A)) _ _ ?_
  rintro ⟨b,a⟩
  change f (along w n a (w.edge b x)) = f (along w (n+1) (Fin.cons b a) x)
  simp [along,Function.Involutive.toPerm]

lemma stationary [Nonempty A] (f : X → ℝ) :
    (𝔼 x, 𝔼 a, f (along w n a x)) = 𝔼 x, f x := by
  have h (a : Word A n) : (𝔼 x, f (along w n a x)) = 𝔼 x, f x :=
    Fintype.expect_equiv (along w n a) _ _ (fun _ => rfl)
  rw [expect_comm]
  simp only [h,Fintype.expect_const]

lemma stationary_one [Nonempty A] (f : X → ℝ) :
    (𝔼 x, 𝔼 a, f (w.edge a x)) = 𝔼 x, f x := by
  have h (a : A) : (𝔼 x, f (w.edge a x)) = 𝔼 x, f x :=
    Fintype.expect_equiv (Function.Involutive.toPerm _ (w.rev a)) _ _ (fun _ => rfl)
  rw [expect_comm]
  simp only [h,Fintype.expect_const]

variable [MetricSpace Y]

lemma scatter_map (f : X → Y) (T : A → X)
    (law : ∀ h : X → ℝ, (𝔼 a, h (T a)) = 𝔼 x, h x) :
    scatter (f ∘ T) = scatter f := by
  have h (x : X) : (𝔼 a, dist (f x) (f (T a))^2) = 𝔼 y, dist (f x) (f y)^2 :=
    law (fun y => dist (f x) (f y)^2)
  simp only [scatter,Function.comp_apply,h]
  exact law (fun x => 𝔼 y, dist (f x) (f y)^2)

def chargeWalk (f g : X → Y) := 𝔼 x, 𝔼 a, dist (f (w.edge a x)) (g x)^2

def journey (f g : X → Y) := 𝔼 x, 𝔼 a, dist (f (along w n a x)) (g x)^2

variable [Nonempty A]

lemma trip [Nonempty X] (f g : X → Y) :
    scatter f ≤ 3*(2*journey w n f g + scatter g) := by
  let T (xa : X × Word A n) := along w n xa.2 xa.1
  have h := compare (f ∘ T) (g ∘ Prod.fst)
  rw [scatter_map f T (by intro h; rw [pair]; exact stationary ..),
    scatter_map g Prod.fst (by intro h; rw [pair]; simp only [Fintype.expect_const]),pair] at h
  exact h

theorem half (f g : X → Y) : chargeWalk w f f ≤ 4*chargeWalk (stay w) f g := by
  unfold chargeWalk
  rw [mul_expect]
  apply expect_le_expect
  intro x _
  rw [pair,Fintype.expect_eq_sum_div_card (ι:=Bool),Fintype.sum_bool]
  simp only [stay,↓reduceIte,Bool.false_eq_true,id_eq,Fintype.card_bool,Nat.cast_ofNat,
    Fintype.expect_const]
  have h := expect_le_expect (s:=univ) fun a _ => double (f (w.edge a x)) (g x) (f x)
  simp only [← mul_expect,expect_add_distrib,Fintype.expect_const] at h
  linarith

end AtgCheck.Poincare
