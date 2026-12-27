import AtgCheck.TagRoutePinBits

/-! Integer contractions at a live bundle boundary. Their L¹ mass multiplies and their spectral price adds, with no fee for the coordinates summed out at their own sites. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Kernel
open TensorRate TensorRate.Copy StageDescent
variable {F Z : Type} [NormedAddCommGroup F]
  {L : Tensor.Layout F X} {A : Tensor.Layout F Y} {B : Tensor.Layout F Z}
  {m : ℕ}

abbrev Table (X Y : Type) := X × Y → ℤ

def mass [Fintype Y] (p : Table X Y) (m : ℕ) :=
  ∀ x, ∑ j, |(p (x,j):ℝ)| ≤ (2:ℝ)^m

def mul [Fintype Y] (p : Table X Y) (q : Table Y Z) : Table X Z :=
  fun t => ∑ i, p (t.1,i) * q (i,t.2)

def eval [Fintype Y] (p : Table X Y) (q : Y → ℤ) :=
  fun x => ∑ i, p (x,i) * q i

def value (f : X → ℤ) : X → ℝ := fun x => f x

variable [Fintype Y] [Fintype Z] {p : Table X Y} {q : Table Y Z}

lemma connect (p : Table X Y) (q : Table Y Z) (d : Z → ℤ) :
    eval (mul p q) d = eval p (eval q d) := by
  funext x
  simp only [eval,mul,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

lemma mass.product (a : mass p n) (b : mass q m) :
    mass (mul p q) (n+m) := by
  intro i
  simp only [mul,Int.cast_sum,Int.cast_mul,pow_add]
  refine (sum_le_sum (s:=univ) fun j _ => abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (a i) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (b j) (abs_nonneg _)

variable [Finite X]

lemma cost (a : Frame.cost (L.prod A) (value p) u)
    (b : Frame.cost (A.prod B) (value q) t) :
    Frame.cost (L.prod B) (value (mul p q)) (u+t) := by
  intro w
  apply ((a w).mul (b w)).res
  apply Obj.res_obj.mpr
  let f := fun y : (X × Z) × Y => ((y.1.1,y.2),(y.2,y.1.2))
  have g : ((L.prod B).prod A).Local ((L.prod A).prod (A.prod B)) f :=
    fun _ _ _ h => ⟨⟨h.1.1,h.2⟩,⟨h.2,h.1.2⟩⟩
  have d := Tensor.Layout.res_pull_contract (tmul (value p) (value q)) g
    (((L.prod B).prod A).pure_const 1)
  have e : (fun y : X × Z => ∑ z, tmul (value p) (value q) (f (y,z))*1) =
      value (mul p q) := by ext; simp [value,mul,tmul,f]
  rw [e] at d
  exact d

omit [Fintype Z] in
lemma price {d : Y → ℤ} (a : Frame.cost (L.prod A) (value p) u)
    (b : Frame.cost A (value d) t) :
    Frame.cost L (value (eval p d)) (u+t) := by
  intro w
  apply ((a w).mul (b w)).res
  apply Obj.res_obj.mpr
  have g : (L.prod A).Local ((L.prod A).prod A) (fun y => (y,y.2)) :=
    fun _ _ _ h => ⟨h,h.2⟩
  have e := Tensor.Layout.res_pull_contract (tmul (value p) (value d)) g
    ((L.prod A).pure_const 1)
  have r : (fun y : X => ∑ z, tmul (value p) (value d) ((y,z),z)*1) =
      value (eval p d) := by ext; simp [value,eval,tmul]
  rw [r] at e
  exact e

end Kernel

end AtgCheck.TagRoute
