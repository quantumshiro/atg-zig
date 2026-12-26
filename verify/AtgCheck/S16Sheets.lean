import AtgCheck.S16Evaluation

/-! Tensor the hierarchical interpolation rows with the inverse
Vandermonde rows in each fiber. The sheet nodes can vary with the
base point. -/
noncomputable section
namespace AtgCheck.Transfer.Chart
open OAI.NumberTheory.Transcendence Arith Multiplier Interpolation Finset Module NumberField
open scoped Classical NumberField
variable {K₀ K F I : Type} [Field K₀] [Field K] [Field F]
variable {n m b h W D t l : ℕ}

variable {C : Rules K₀ n m b h W} {σ : K₀ →+* ℂ}

structure Sheets (C : Rules K₀ n m b h W) (σ : K₀ →+* ℂ) where
  disc : Polydisc n
  point : ∀ a, disc.contains a → Nodes b → Point C σ
  base : ∀ a h j, (point a h j).a = a
  distinct : ∀ a h, Function.Injective (fun j => (point a h j).z)

def roots (s : Sheets C σ) (a : Domain n) (p : s.disc.contains a) :=
  fun k => (s.point a p k).z

structure Control (s : Sheets C σ) (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  base : s.disc.loss ≤ R
  coord : ∀ a h j i, ‖(s.point a h j).x i‖ ≤ (2:ℝ)^R
  den : ∀ a h j, ‖(s.point a h j).den‖ ≤ (2:ℝ)^R
  inverse : ∀ a h k j, ‖Interpolation.weight (roots s a h) k j‖ ≤ (2:ℝ)^R

def inverse (g : Scheme n D) (z : Grid n D → Nodes b → ℂ) (j i : Columns n b D) :=
  g.multiplier j.1 i.1 * Interpolation.weight (z i.1) j.2 i.2

theorem orthogonal (g : Scheme n D) (z : Grid n D → Nodes b → ℂ)
    (inj : ∀ i, Function.Injective (z i)) (j k : Columns n b D) :
    ∑ i, inverse g z j i * basis (g.point i.1) (z i.1 i.2) k = if j = k then 1 else 0 := by
  rw [Fintype.sum_prod_type]
  have per (i : Grid n D) :
      ∑ a : Nodes b, inverse g z j (i,a) * basis (g.point i) (z i a) k =
        g.multiplier j.1 i * mono k.1 (g.point i) * (if j.2 = k.2 then 1 else 0) := by
    rw [←delta (inj i),mul_sum]
    exact sum_congr rfl fun a _ => by unfold inverse basis mono;ring
  simp only [per,←sum_mul,g.exact_on]
  by_cases e : j.1 = k.1 <;> simp [Prod.ext_iff,e]

theorem recover (g : Scheme n D) (z : Grid n D → Nodes b → ℂ)
    (inj : ∀ i, Function.Injective (z i)) (c : Columns n b D → ℂ) (j : Columns n b D) :
    c j = ∑ i, inverse g z j i * ∑ k, basis (g.point i.1) (z i.1 i.2) k * c k := by
  simp only [mul_sum,←mul_assoc]
  rw [sum_comm]
  simp only [←sum_mul,orthogonal g z inj]
  simp

end AtgCheck.Transfer.Chart
