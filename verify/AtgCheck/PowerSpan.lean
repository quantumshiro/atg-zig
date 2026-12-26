import OAI.NumberTheory.Transcendence.TensorRate.Distance
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-! A fixed tensor format gives only polynomially many monomials in
a repeated entry. The span of repetitions of a convergent family is
closed. This proves the limit step without regularity hypotheses on
the spectral functional. -/
noncomputable section
namespace AtgCheck.Laurent
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology
open Filter Finset
variable {S X Y K I J : Type}

variable [Fintype X] {n : ℕ}

def coordinates (n : ℕ) (z : X → ℂ) (t : X → Fin (n+1)) :=
  ∏ i, z i ^ (t i).val

lemma component (z : X → ℂ) (w : Fin n → X) :
    coordinates n z (wordType w) = tpow z n w := by
  have e := Fintype.prod_fiberwise w (fun j => z (w j))
  change _ = ∏ j, z (w j)
  rw [← e]
  refine prod_congr rfl fun i _ => ?_
  rw [show (∏ j : {j // w j = i}, z (w j)) = ∏ _j : {j // w j = i}, z i from
      prod_congr rfl (fun j _ => congrArg z j.property),
      prod_const,card_univ]
  simp [wordType]

theorem limits {l : Filter I} [l.NeBot] {f : I → X → ℂ} {v : X → ℂ}
    (h : Tendsto f l (𝓝 v)) (P : I → Prop) (hp : ∀ᶠ i in l, P i) (n : ℕ) :
    ∃ (D : Type) (_ : Fintype D) (a : D → I) (c : D → ℂ),
      (∀ j, P (a j)) ∧ Fintype.card D ≤ Fintype.card (X → Fin (n+1)) ∧
       ∑ j, c j • tpow (f (a j)) n = tpow v n := by
  let data (j : {i // P i}) := coordinates n (f j)
  have conv : Tendsto (fun i => coordinates n (f i)) l (𝓝 (coordinates n v)) :=
    tendsto_pi_nhds.mpr fun x =>
      tendsto_finsetProd _ fun i _ => ((tendsto_pi_nhds.mp h) i).pow _
  have member : coordinates n v ∈ Submodule.span ℂ (Set.range data) :=
    (Submodule.span ℂ (Set.range data)).closed_of_finiteDimensional.mem_of_tendsto conv
      (hp.mono fun i hi => Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
  obtain ⟨D,a,_,same,lin⟩ := exists_linearIndependent' ℂ data
  let := lin.finite
  let := Fintype.ofFinite D
  rw [← same] at member
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp member
  have le := lin.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at le
  refine ⟨D, ‹Fintype D›,fun i => (a i).val,c,fun i => (a i).property,le,?_⟩
  funext w
  simpa only [Finset.sum_apply,Pi.smul_apply,Function.comp_apply,data,component] using
    congrFun hc (wordType w)

end AtgCheck.Laurent
