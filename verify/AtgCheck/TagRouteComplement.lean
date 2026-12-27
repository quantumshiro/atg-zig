import AtgCheck.TagRouteWiring

/-! Given a pair of active slot embeddings, complete the output-to-input map by the increasing order isomorphism on complementary addresses. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Complete
variable {m : ℕ} (src dst : I ↪ Fin m)

abbrev used (f : I ↪ Fin m) := Set.range f
abbrev idle (f : I ↪ Fin m) := (used f)ᶜ

def matchUsed : used dst ≃ used src :=
  (Equiv.ofInjective _ dst.injective).symm.trans (Equiv.ofInjective _ src.injective)

lemma matched (i : I) :
    matchUsed src dst ⟨dst i,Set.mem_range_self i⟩ =
    ⟨src i,Set.mem_range_self i⟩ := by
  let e := Equiv.ofInjective _ dst.injective
  exact congrArg (Equiv.ofInjective _ src.injective) (e.symm_apply_apply i)

abbrev Extension :=
  {e : Equiv.Perm (Fin m) // ∀ x : used dst, e x = matchUsed src dst x}

def remaining := Equiv.Set.compl (matchUsed src dst)

lemma size : Fintype.card (idle dst) = Fintype.card (idle src) := by
  exact (Fintype.card_compl_set (used dst)).trans
    ((congrArg (Fintype.card (Fin m) - ·) (Fintype.card_congr (matchUsed src dst))).trans
      (Fintype.card_compl_set (used src)).symm)

def increasing : idle dst ≃o idle src :=
  (Fintype.orderIsoFinOfCardEq _ (size src dst)).symm.trans (Fintype.orderIsoFinOfCardEq _ rfl)

def canonical : Extension src dst := (remaining src dst).symm (increasing src dst).toEquiv

def address : Equiv.Perm (Fin m) := (canonical src dst).val

lemma active (i : I) : address src dst (dst i) = src i :=
  ((canonical src dst).property ⟨dst i,Set.mem_range_self i⟩).trans
    (congrArg Subtype.val (matched src dst i))

lemma inactive (i : idle dst) : address src dst i = increasing src dst i :=
  congrArg Subtype.val
    (Equiv.congr_fun ((remaining src dst).apply_symm_apply (increasing src dst).toEquiv) i)

end Complete

end AtgCheck.TagRoute
