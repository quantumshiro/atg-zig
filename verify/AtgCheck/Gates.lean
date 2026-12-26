import AtgCheck.Degree
import OAI.NumberTheory.Transcendence.TensorRate.Copy.Packing

/-! A signed transfer with two returned registers. A branch can be
executed at either endpoint or across a wire of the adjacent degree. -/
noncomputable section
namespace AtgCheck.Motion
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open scoped Classical Pointwise RealInnerProductSpace

variable {P S K X T U : Type}

/-- Each branch acts on one symbol and two ends of a returned wire.
Summing the branches gives the identity in both indices. -/
structure Gate (P : Type) where
  Reg : Type
  rf : Fintype Reg
  rn : Nonempty Reg
  Alt : Type
  af : Fintype Alt
  an : Nonempty Alt
  row : Alt → P → P → Reg → Reg → ℤ
  unity : ∀ i j u v, ∑ k, row k i j u v = if i = j ∧ u = v then 1 else 0

attribute [instance] Gate.rf Gate.rn Gate.af Gate.an

namespace Gate
variable {p d : ℕ}

def split (hd : d ≤ p) : Gate (Fin p) where
  Reg := Blade p d
  rf := inferInstance
  rn := blade_ne hd
  Alt := Bool
  af := inferInstance
  an := inferInstance
  row k i j u v := if k then up i j u v else down i j u v
  unity i j u v := by simp [anticommutator]

def chain [Fintype P] (f g : Gate P) : Gate P where
  Reg := f.Reg × g.Reg
  rf := inferInstance
  rn := inferInstance
  Alt := f.Alt × g.Alt
  af := inferInstance
  an := inferInstance
  row k i j u v := ∑ l, f.row k.1 l j u.1 v.1 * g.row k.2 i l u.2 v.2
  unity i j u v := by
    rw [Finset.sum_comm]
    simp_rw [Fintype.sum_prod_type]
    simp only [← Finset.sum_mul,← Finset.mul_sum,unity]
    by_cases h : u.2 = v.2 <;> simp [h,mul_ite,Prod.ext_iff,ite_and,Eq.comm (a := i)]

variable [Field K] [Finite X] [Fintype T] [Nonempty T] [Fintype U] [Nonempty U]

lemma hub (π : Price K S) (a b z : S) (L : Layout S X)
    (u : X → T) (f : X → U → ℤ) (g : X → T → U → ℤ)
    (hu : L.At a u) (hf : L.At b f) (hg : L.At z g)
    {t : X → ℤ} (eq : ∀ x, t x = ∑ r, f x r * g x (u x) r) :
    Fits π (tensorObj L (fun x => (t x : K)))
      (π.d a z * bits T + π.d b z * bits U) := by
  let R := (Layout.atom z T).prod (Layout.wire b z U)
  let q (x : X × T × U × U) := ((u x.1,x.2.1),x.2.2)
  let F (x : X × T × U × U) := (f x.1 x.2.2.1 : K)
  let G (x : X × T × U × U) := (g x.1 x.2.1 x.2.2.2 : K)
  have loc : (L.prod R).Local ((Layout.wire a z T).prod (Layout.wire b z U)) q := by
    intro s x y h
    exact ⟨⟨by rintro rfl; exact hu _ _ h.1, h.2.1⟩,h.2.2⟩
  have lf : (L.prod R).At b F := by
    intro x y h
    exact congrArg Int.cast (congr (hf _ _ h.1) (h.2.2.1 rfl))
  have lg : (L.prod R).At z G := by
    intro x y h
    exact congrArg Int.cast (congr (congr (hg _ _ h.1) (h.2.1 rfl)) (h.2.2.2 rfl))
  rw [← π.edge,← π.edge]
  refine ((fits_self _ _).mul (fits_self _ _)).res ?_
  rw [← Raw.prod_obj,Obj.res_obj]
  have h := Layout.res_pull_contract (tmul (wire T K) (wire U K)) loc (lf.pure.mul lg.pure)
  have result : (fun x => (t x : K)) =
      fun y => ∑ w, tmul (wire T K) (wire U K) (q (y,w)) * (F (y,w)*G (y,w)) := by
    funext x
    simp [eq,Fintype.sum_prod_type,tmul,q,F,G,wire,ite_mul,Finset.sum_ite_eq]
  change ((Layout.wire a z T).prod (Layout.wire b z U)).Res
    (tmul (wire T K) (wire U K)) L (fun x => (t x : K))
  rw [result]
  exact h

end Gate
end AtgCheck.Motion
