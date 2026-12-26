import AtgCheck.StrictGain

/-! Regular undirected multigraphs specified by a list of involutions.
Self-loops are allowed in the intermediate construction. -/
noncomputable section
namespace AtgCheck.Poincare
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Finset
open scoped BigOperators Classical
local instance : Laws := Laws.hwAssembled

variable {I G : Type} [AddCommGroup G] [Fintype I] [Fintype G]
  (p : Price ℚ (I → G)) {s : Finset I} {t : ℝ}

structure Walk (X A : Type) where
  edge : A → X → X
  rev (a : A) : Function.Involutive (edge a)

variable {X A : Type} [Fintype X] [Fintype A]

def spread (q : Price ℚ X) := 𝔼 x, 𝔼 y, hop q x y

def cost (w : Walk X A) (q : Price ℚ X) := 𝔼 a, move q (w.edge a)

def Bound (w : Walk X A) (c : ℝ) := ∀ q : Price ℚ X, spread q ≤ c*cost w q

lemma cost_nn (w : Walk X A) (q : Price ℚ X) : 0 ≤ cost w q :=
  expect_nonneg fun i _ => move_pos q (w.edge i)

lemma Bound.enlarge {w : Walk X A} {c d : ℝ} (h : Bound w c) (le : c ≤ d) :
    Bound w d := fun q => (h q).trans (mul_le_mul_of_nonneg_right le (cost_nn w q))

def uniform (bit : ∀ a : G, a+a = 0) : Walk G G where
  edge a x := x+a
  rev a x := by simp only [add_assoc,bit,add_zero]

lemma initial (bit : ∀ a : G, a+a=0) : Bound (uniform bit) 1 := by
  intro q
  rw [one_mul,spread,pairs]
  exact le_rfl

def lift (w : Walk G A) (i : I) (a : A) (x : I → G) :=
  Function.update x i (w.edge a (x i))

omit [AddCommGroup G] [Fintype I] [Fintype G] [Fintype A] in
lemma back (w : Walk G A) (i : I) (a : A) : Function.Involutive (lift w i a) := by
  intro x
  simp only [lift,Function.update_self,Function.update_idem,w.rev a (x i)]
  simp

lemma update (i : I) (f : (I → G) → ℝ) :
    (𝔼 x, 𝔼 a, f (Function.update x i a)) = 𝔼 x, f x := by
  let T (y : (I → G) × G) := (Function.update y.1 i y.2, y.1 i)
  have inv : Function.Involutive T := by
    intro y
    simp [T]
  have r := Fintype.expect_equiv (Function.Involutive.toPerm T inv)
    (fun y => f (Function.update y.1 i y.2)) (fun y => f y.1) (fun _ => rfl)
  simpa only [pair,Fintype.expect_const] using r

lemma marginal (i : I) (f : G → ℝ) :
    (𝔼 x : I → G, f (x i)) = 𝔼 a, f a := by
  rw [← update i (fun x => f (x i))]
  simp only [Function.update_self,Fintype.expect_const]

lemma charge (i : I) :
    V p {i} = 𝔼 x : I → G, spread (p.pull (Function.update x i)) := by
  have e (x y : I → G) :
      x+mask {i} y = Function.update x i (x i+y i) := by
    ext j
    by_cases h : j=i <;> simp [mask,h]
  have a (x : I → G) :
      (𝔼 h, hop p x (x + mask {i} h)) = 𝔼 b, hop p x (Function.update x i b) := by
    simp only [e]
    rw [marginal i (fun u => hop p x (Function.update x i (x i+u)))]
    exact Fintype.expect_equiv (Equiv.addLeft (x i)) _ _ (fun _ => rfl)
  rw [avg]
  unfold shift
  rw [expect_comm]
  simp only [a]
  rw [← update i (fun x => 𝔼 b, hop p x (Function.update x i b))]
  simp only [Function.update_idem,spread,hop,Price.d_pull]

lemma changed (w : Walk G A) (i : I) :
    (𝔼 x : I → G, cost w (p.pull (Function.update x i))) =
      𝔼 a, move p (lift w i a) := by
  unfold cost
  rw [expect_comm]
  apply expect_congr rfl
  intro a _
  unfold move
  rw [← update i (fun x => hop p x (lift w i a x))]
  simp only [lift,Function.update_idem,Function.update_self,hop,Price.d_pull]

theorem tensor {w : Walk G A} {c : ℝ} (h : Bound w c) :
    W p ≤ c*(∑ i, 𝔼 a, move p (lift w i a)) := by
  rw [W,mul_sum]
  apply sum_le_sum
  intro i _
  rw [charge,← changed,mul_expect]
  exact expect_le_expect fun _ _ => h _

end AtgCheck.Poincare
