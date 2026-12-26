import AtgCheck.S16Ultra

/-! Lift the scalars of a linear combination, leaving the monomials'
coefficient tensors unchanged. All entries use one joint denominator. -/
noncomputable section
namespace AtgCheck.Transfer
open NumberField Module OAI.NumberTheory.Transcendence Arith Filter Finset
open scoped NumberField Classical ComplexConjugate
variable {K I : Type} [Field K] [NumberField K] [Fintype I]

open OAI.NumberTheory.Transcendence.TensorRate.Copy Multiplier
open NumberField.InfinitePlace
open Tensor Tensor.Robust


variable {P : Bound I} {d h q k t : ℕ} {M w g H A Q U δ e ε : ℝ}
variable {X Y : I → ℂ} {x y : I → K}

namespace Prime
variable {R J : Type} [NormedField R] [IsUltrametricDist R]
variable {p : ℕ} {v : FinPlace K} {s : Finset (FinPlace K)}

variable [Fintype J]

abbrev atv (v : FinPlace K) := algebraMap K (Local v)

@[simp] lemma norm_atv (v : FinPlace K) (x : K) : ‖atv v x‖ = v.abv x :=
  Place.norm_algebraMap _ _

def focus (v : FinPlace K) (z : Local v) (w : FinPlace K) : Local w :=
  if h : v = w then h ▸ z else 0

@[simp] lemma focus_self (v : FinPlace K) (z : Local v) : focus v z v = z := by simp [focus]

lemma away {w : FinPlace K} (h : w ≠ v) (z : Local v) : focus v z w = 0 :=
  dif_neg h.symm

def combine {F : Type} [CommRing F] (c : J × I → F) (u : J → F) (i : I) :=
  ∑ j, u j * c (j,i)

omit [NumberField K] [Fintype I] in
lemma mapped {F : Type} [CommRing F] (σ : K →+* F) (c : J × I → K) (u : J → K) (i : I) :
    σ (combine c u i) = combine (σ ∘ c) (σ ∘ u) i := by simp [combine]

lemma single {c : J × I → K} {u : K} {z : Local v}
    (a : ‖atv v u - z‖ ≤ (2:ℝ)^Height.radius c 1 q v) (j : J) (i : I) :
    ‖atv v u * atv v (c (j,i)) - z * atv v (c (j,i))‖ ≤ v.abv (2^q) := by
  rw [←sub_mul,norm_mul,norm_atv]
  apply (mul_le_mul a (Height.at_place c (.fin v) (j,i))
    (v.abv.nonneg _) (by positivity)).trans
  rw [Height.modulus,pow_one,div_mul_cancel₀ _ (Height.pos ..).ne']

theorem lift (c : J × I → K) (v : FinPlace K) (z : J → Local v)
    (budget : threshold K + q + Height.debt c ≤ A) :
    ∃ u : J → K, (∀ σ : Trace.Emb K, ∀ j, ‖σ (u j)‖ ≤ (2:ℝ)^A) ∧
      (∀ i, ‖atv v (combine c u i) - combine (atv v ∘ c) z i‖ ≤ v.abv (2^q)) ∧
      ∀ w : FinPlace K, w ≠ v → ∀ i, w.abv (combine c u i) ≤ w.abv (2^q) := by
  choose u h r using fun j => Multiplier.lift {v} (focus v (z j))
    (fun w e => away (by simpa using e) _) budget
  have all (w : FinPlace K) (i : I) :
      ‖atv w (combine c u i) - combine (atv w ∘ c) (fun j => focus v (z j) w) i‖ ≤
        w.abv (2^q) := by
    rw [mapped,combine,combine,←sum_sub_distrib]
    exact add_many (w.abv.nonneg _) (fun j _ => single (r j w) j i)
  exact ⟨u,fun σ j => h j σ,fun i => by simpa using all v i,
    fun w hw i => by simpa only [away hw,combine,zero_mul,sum_const_zero,sub_zero,norm_atv] using all w i⟩

end Prime
end AtgCheck.Transfer
