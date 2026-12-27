import AtgCheck.TagRouteLsd

/-! Skipping the dummy slots reads the unique sorted list of the real records in stable order. -/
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

namespace Skip
variable (x : Fin n ↪ Fin L)

lemma count : Fintype.card (Set.range x) = n :=
  (Fintype.card_congr (Equiv.ofInjective _ x.injective)).symm.trans (Fintype.card_fin _)

def ordered := Fintype.orderIsoFinOfCardEq _ (count x)

def read : Equiv.Perm (Fin n) :=
  (ordered x).toEquiv.trans (Equiv.ofInjective _ x.injective).symm

lemma slot (i : Fin n) : x (read x i) = (ordered x i).val :=
  congrArg Subtype.val ((Equiv.ofInjective _ x.injective).apply_symm_apply (ordered x i))

lemma monotone : StrictMono (x ∘ read x) := by
  intro i j h
  rw [Function.comp_apply,Function.comp_apply,slot,slot]
  exact (ordered x).strictMono h

theorem permutation {R : Type} [LinearOrder R] (f : Fin n → R)
    (st : ∀ i j, f i < f j ∨ f i = f j ∧ i < j → x i < x j) :
    read x = Tuple.sort f := by
  apply Tuple.eq_sort_iff.mpr
  constructor
  · intro i j a
    by_contra! e
    exact (st _ _ (Or.inl e)).not_ge ((monotone x).monotone a)
  intro i j a e
  by_contra! u
  rcases u.lt_or_eq with z|z
  · exact (st _ _ (Or.inr ⟨e.symm,z⟩)).not_ge ((monotone x) a).le
  exact a.ne ((read x).injective z.symm)

end Skip
end Radix

end AtgCheck.TagRoute
