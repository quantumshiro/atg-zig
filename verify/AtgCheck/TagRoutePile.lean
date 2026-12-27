import AtgCheck.TagRouteBuffer

/-! Summing disjoint local moves. Neither the width estimate nor the availability estimate loses a factor equal to the number of selected balls. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

open Motif
structure Pile (A : J → Scope I) where
  action : ∀ j, Move (A j).D (A j).E

namespace Pile
open Motif
variable {A : J → Scope I} [Fintype J] [Fintype I]
    {F : J → Finset X} {v : I → X} {x : I → ℝ} {s h : ℕ} {C : ℝ}

def back (U : Pile A) (i : I) := ∑ j, Buffer.returned (A j) (U.action j) i
def take (U : Pile A) (i : I) := ∑ j, Buffer.released (A j) (U.action j) i
def cash (U : Pile A) (C : ℝ) := ∑ j, Buffer.change (A j) C (U.action j)

structure Paid (U : Pile A) (x : I → ℝ) (h s k : ℕ) (C : ℝ) : Prop where
  small : ∀ j, Fintype.card (A j).D ≤ s
  local_drop : ∀ j, Saves (U.action j) (A j).ball ((A j).values x) h s k C
  unique : ∀ i j t, (A j).watches i → (A t).watches i → j=t

variable {U : Pile A} (ok : U.Paid x h s k C)
include ok

omit [Fintype I] in
lemma Paid.single (d : ∀ j, (A j).D → ℕ) (i : I) (l : ℕ)
    (u : ∀ j a, d j a ≤ l) :
    (∑ j, Buffer.write (A j) (d j) i) ≤ s*l := by
  by_cases e : ∃ j, Buffer.write (A j) (d j) i ≠ 0
  · obtain ⟨j,e⟩ := e
    rw [Fintype.sum_eq_single j]
    · exact Buffer.cap _ (u j) (ok.small j) _
    intro v t
    exact of_not_not fun a => t (ok.unique i _ _ (Buffer.watches _ a) (Buffer.watches _ e))
  rw [sum_eq_zero (fun j _ => of_not_not fun a => e ⟨j,a⟩)]
  exact Nat.zero_le _

omit [Fintype I] in
lemma Paid.back (i : I) : U.back i ≤ s*(s*k) :=
  ok.single (fun j => (U.action j).supply ∘ Sum.inl) i (s*k)
    (fun j _ => (ok.local_drop j).supply _)

omit [Fintype I] in
lemma Paid.take (i : I) : U.take i ≤ s*k :=
  ok.single (fun j => (U.action j).consume) i k (fun j => (ok.local_drop j).width)

omit [Fintype I] in
lemma Paid.needed {i : I} (z : U.take i ≠ 0) : 1/(h:ℝ) ≤ x i := by
  have e : ∃ j, Buffer.released (A j) (U.action j) i ≠ 0 := by
    by_contra! v
    exact z (sum_eq_zero (fun j _ => v j))
  obtain ⟨j,e⟩ := e
  obtain ⟨d,a,f⟩ := Buffer.touched _ e
  have b := (ok.local_drop j).needed d f
  rwa [Scope.values,a] at b

lemma Paid.total :
    U.cash C + need x U.back - need x U.take + Fintype.card J*(k/(2*(h:ℝ))) ≤ 0 := by
  have d (j) : Buffer.change (A j) C (U.action j) +
      need x (Buffer.returned (A j) (U.action j)) -
      need x (Buffer.released (A j) (U.action j)) + k/(2*(h:ℝ)) ≤ 0 := by
    rw [Buffer.conservation]
    linarith only [(ok.local_drop j).drop]
  have a := sum_nonpos (s:=univ) fun j _ => d j
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at a
  have e (v : J → I → ℕ) : need x (fun i => ∑ j, v j i) = ∑ j, need x (v j) := by
    simp only [need,Nat.cast_sum,sum_mul]; rw [sum_comm]
  unfold cash Pile.take Pile.back
  rw [e,e]
  exact a

end Pile

end AtgCheck.TagRoute
