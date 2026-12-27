import AtgCheck.TagRouteAction

/-! The coupled signed path sum is exactly the sum in Lemma 9.2. This identifies both end states from local cut identities, without a global gluing premise. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Digit
open Templates Substitution
variable {p : Parameters}

namespace Stage.Action
variable [Fintype I] {Y : I → Type} {S : Stage p Y l} (A : S.Action)

lemma exact (x : ∀ i, Y i) :
    contract (fun a => A.path a x) (fun a => A.data a x) Path.exactValue = S.value x := by
  rw [contract,Fintype.sum_sigma]
  refine sum_congr rfl fun h _ => ?_
  by_cases e : (S.tally h).accepts p
  · simp only [data,e,if_true,path,term,Meter.scalar]
    rw [(A.batch h).exact]
    exact congrArg ((2:ℚ)^(S.tally h).exponent * ·)
      (prod_congr rfl fun i _ => (A.correct i (h i) (x i)).symm)
  simp [data,e,term,Meter.scalar]

lemma kept (x : ∀ i, Y i) :
    contract (fun a => A.path a x) (fun a => A.data a x) Path.kept = A.grow.value x := by
  rw [contract,Fintype.sum_sigma,value,← A.split.sum_comp (fun h => A.grow.term h x)]
  simp only [Series,Fintype.sum_sigma]
  refine sum_congr rfl fun h _ => ?_
  by_cases e : (S.tally h).accepts p
  · simp only [data,e,if_true,path,term,A.profiles]
    rw [(A.batch h).retained]
    rfl
  simp [data,term,A.profiles,e]

theorem near (ok : A.admits) (x : ∀ i, Y i) : Near p.z (S.value x) (A.grow.value x) := by
  rw [← A.exact x,← A.kept x]
  exact substitution _ _ (ok x)

end Stage.Action
end Digit

end AtgCheck.TagRoute
