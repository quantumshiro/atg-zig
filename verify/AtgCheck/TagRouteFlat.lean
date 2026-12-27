import AtgCheck.TagRouteStable

/-! Flattening fixed-width packets preserves lexicographic order, also for the final incompletely occupied block. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Radix
open Packing
variable {L q d b m g a r : ℕ}

def flat (i : Fin m) (j : Fin q) := finProdFinEquiv (i,j)

lemma early {i t : Fin m} (e : i < t) (j w : Fin q) : flat i j < flat t w := by
  change j.val + q*i.val < w.val + q*t.val
  have a := Nat.mul_le_mul_left q (show i.val+1 ≤ t.val from e)
  rw [Nat.mul_add,Nat.mul_one] at a
  omega

lemma tied (i : Fin m) {j w : Fin q} (e : j < w) : flat i j < flat i w :=
  Nat.add_lt_add_right e _

lemma lex {i t : Fin m} {j w : Fin q} (e : flat i j < flat t w) :
    i < t ∨ i = t ∧ j < w := by
  rcases lt_trichotomy i t with a|a|a
  · exact Or.inl a
  · subst t
    exact Or.inr ⟨rfl,Nat.lt_of_add_lt_add_right (show j.val+q*i.val < w.val+q*i.val from e)⟩
  exact False.elim ((early a _ _).not_ge e.le)

lemma lex_split (p : 0 < q) {i j : Fin L} (e : i < j) :
    (split p L i).1 < (split p L j).1 ∨
    (split p L i).1 = (split p L j).1 ∧ (split p L i).2 < (split p L j).2 := by
  apply lex
  change i.val%q+q*(i.val/q) < j.val%q+q*(j.val/q)
  rwa [Nat.mod_add_div,Nat.mod_add_div]

lemma coordinates {i t : Fin m} {j w : Fin q} (e : flat i j = flat t w) :
    i = t ∧ j = w := Prod.mk.inj (finProdFinEquiv.injective e)

def unflat (j : Fin (m*q)) : Fin m × Fin q := finProdFinEquiv.symm j

lemma row (j : Fin (m*q)) : (unflat j).1.val = j.val/q := rfl

@[simp] lemma linear (j : Fin (m*q)) : flat (unflat j).1 (unflat j).2 = j :=
  finProdFinEquiv.apply_symm_apply _

lemma lex_unflat {i j : Fin (m*q)} (e : i < j) :
    (unflat i).1 < (unflat j).1 ∨
    (unflat i).1 = (unflat j).1 ∧ (unflat i).2 < (unflat j).2 :=
  lex (by simpa using e)

end Radix

end AtgCheck.TagRoute
