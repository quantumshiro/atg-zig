import AtgCheck.TagRouteWords

/-! Identification of the actual sum over retained symbols with the low-then-high truncation of Lemma 9.2. This includes removal of old exponents outside the precision window. -/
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

namespace Tray
variable (Z : Tray p)

lemma prices (j : ℤ) (x : Z.Input) (f g : Z.Flags) :
    (∏ i, Batch.inner (Z.path j x).z (Z.path j x).G (Z.path j x).l i (f i) (g i)) =
    ∏ i, (Z.block i).channel (f i) (g i) (x i) :=
  prod_congr rfl fun i _ => (Z.block i).channels _ _ _

theorem retained (j : ℤ) (x : Z.Input) :
    (Z.path j x).kept = ∑ w, Z.output j w x := by
  rw [← Z.split.sum_comp (fun w => Z.output j w x)]
  change _ = ∑ u : Z.Address, Z.output j (Z.word u) x
  simp only [Address,Fintype.sum_sigma]
  have eq (f g : Z.Flags) : (∑ u : Z.Payload f g, Z.output j (Z.word ⟨f,g,u⟩) x) =
      (if threshold p j then (2:ℚ)^j * (if Z.test f then
      if Z.test g then ∏ i, (Z.block i).channel (f i) (g i) (x i) else 0 else 0)
      else 0) := (Z.masks f g x j).symm
  simp_rw [eq]
  rw [Path.kept,Batch.retained,Z.agrees]
  have a : (Z.path j x).inside = threshold p j := rfl
  rw [a]
  simp only [path,Batch.inner,Strip.channels]
  by_cases h : threshold p j
  · simp only [if_pos h,mul_sum]
    refine sum_congr rfl (fun f _ => ?_)
    by_cases b : Z.test f
    · simp only [if_pos b,mul_sum]
      rfl
    simp [b]
  simp [h]

end Tray
end Digit

end AtgCheck.TagRoute
