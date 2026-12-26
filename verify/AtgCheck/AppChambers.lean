import AtgCheck.AppFan

/-! The asymptotic width charges for distributing and gathering digits,
and the Gaussian symmetry identifying the threshold integral. -/
noncomputable section
namespace AtgCheck.Abelian
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Finset
variable {C I : Type} {A : I → Type} [AddCommGroup C] [∀ i, AddCommGroup (A i)]

variable (f : ∀ i, C →+ A i)

open TensorRate Pole DiagonalPrice MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Topology

variable [Fintype I] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (x : I → E)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def widthStep (t : ℝ) (v : Chamber x) (p : E) (q : Finset E) :=
  let s := (tips (normals x)).image (fun z => p + t • z)
  W (s ∪ q.image (fun y => (t+1) • tip (normals x) v + y)) - W s

def into (t : ℝ) :=
  ∑ v, ∑ i, weight f (reading x v) i * widthStep x t v (x i) {0}

def outOf (t : ℝ) :=
  ∑ v, ∑ i, weight f (reading x v) i * widthStep x t v 0 (later x v i)

variable [Nonempty I] [Finite C]

theorem into_limit (sep : Separates f) : Tendsto (into f x)
    atTop (𝓝 (bits C * W (tips (normals x)) - expectation f x)) := by
  rw [← (gathering f x sep).2]
  apply tendsto_finsetSum
  intro v _
  apply tendsto_finsetSum
  intro i _
  exact tendsto_const_nhds.mul (gaussian.limit (tip_mem _ v) (singleton_nonempty _) (x i))

theorem out_limit (sep : Separates f) : Tendsto (outOf f x)
    atTop (𝓝 (bits C * W (tips (normals x)) + expectation f x)) := by
  rw [← distributing f x sep]
  apply tendsto_finsetSum
  intro v _
  apply tendsto_finsetSum
  intro i _
  exact tendsto_const_nhds.mul (gaussian.limit (tip_mem _ v) (later_ne x v i) 0)

def cutValue := normalizer / 2 *
  ∫ g, (∫ t, level f (heights x g) t) ∂stdGaussian E

theorem gaussian_identity (sep : Separates f) :
    Integrable (fun g => ∫ t, level f (heights x g) t) (stdGaussian E) ∧
    cutValue f x = expectation f x := by
  have pos := (gathering f x sep).1
  have hμ : MeasurePreserving (fun g => -g) (stdGaussian E) (stdGaussian E) :=
    ⟨by fun_prop,stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  have neg : Integrable (fun g => ordered f x (-g)) (stdGaussian E) :=
    (hμ.integrable_comp pos.aestronglyMeasurable).mpr pos
  have change : (∫ g, ordered f x (-g) ∂stdGaussian E) =
      ∫ g, ordered f x g ∂stdGaussian E := by
    rw [← integral_map hμ.measurable.aemeasurable (f := ordered f x)
      (by rw [hμ.map_eq]; exact pos.aestronglyMeasurable),hμ.map_eq]
  have e : (fun g => ∫ t, level f (heights x g) t) =
      (fun g => ordered f x g + ordered f x (-g)) := by
    funext g
    have reflect : heights x (-g) = -heights x g := by
      funext i
      simp [heights]
    rw [(cut_integral f sep _).2,ordered,ordered,reflect]
  unfold cutValue expectation
  rw [e,integral_add pos neg,change]
  exact ⟨pos.add neg,by ring⟩

end AtgCheck.Abelian
