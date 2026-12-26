import AtgCheck.TaskAgreement

/-! The full sum over padded strings equals the restricted sum used by
the finite evaluator, both with signs and before cancellation. -/
noncomputable section
namespace AtgCheck.Tasks
open Finset
open scoped Classical
variable {P X M T D : Type}

def extend (D : Type) (f : (M → Bool) → ℤ) (s : M ⊕ D → Bool) :=
  if s ∘ Sum.inr = fun _ => false then f (s ∘ Sum.inl) else 0

theorem sum_extend [Fintype M] [Fintype D] (f : (M → Bool) → ℤ)
    (map : ℤ → ℤ) (zero : map 0 = 0) :
    ∑ s, map (extend D f s) = ∑ b, map (f b) := by
  let e := Equiv.sumArrowEquivProdArrow M D Bool
  rw [← e.symm.sum_comp (fun s => map (extend D f s)),Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  have t (d : D → Bool) : extend D f (e.symm (b,d)) =
      if d = fun _ => false then f b else 0 := by
    have hp : e.symm (b,d) ∘ Sum.inr = d := rfl
    have hm : e.symm (b,d) ∘ Sum.inl = b := rfl
    by_cases hv : d = fun _ => false
    · rw [extend, if_pos (hp.trans hv), if_pos hv, hm]
    rw [extend,if_neg (fun h => hv (hp.symm.trans h)),if_neg hv]
  rw [Fintype.sum_eq_single (fun _ => false)]
  · rw [t,if_pos rfl]
  intro v ne
  rw [t,if_neg ne,zero]

namespace Ports
variable (g : Ports P X M T) [Fintype P] [Fintype T] [Fintype M]

def path (D : Type) (ks : List Key) (x : X → Bool) :=
  extend D (fun b => ∏ t, g.perTask ks x b t)

theorem contraction [Fintype D] {ks : List Key} (h : g.Covers ks) (x : X → Bool) :
    (∑ s : M ⊕ D → Bool, g.path D ks x s) = ∑ b, g.value x b := by
  unfold path
  simp_rw [g.realizes h]
  exact sum_extend _ id rfl

theorem multiplicity [Fintype D] {ks : List Key} (h : g.Covers ks) (x : X → Bool) :
    (∑ s : M ⊕ D → Bool, |g.path D ks x s|) = ∑ b, |g.value x b| := by
  unfold path
  simp_rw [g.realizes h]
  exact sum_extend _ (|·|) abs_zero

theorem paths [Fintype D] {ks : List Key} (h : g.Covers ks) (x : X → Bool) :
    (∑ s : M ⊕ D → Bool, |g.path D ks x s|) ≤ (2:ℤ)^Fintype.card M := by
  rw [g.multiplicity h]
  refine (sum_le_sum (fun b _ => g.bounded x b)).trans ?_
  simp

end Ports
end AtgCheck.Tasks
