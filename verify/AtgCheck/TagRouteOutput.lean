import AtgCheck.TagRouteChoice

/-! One contraction has the claimed grouped value after both independent cut tests and removal of inadmissible old exponents. -/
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

namespace Fusion
variable [Fintype I] (F : Fusion p I)

def pass (j : ℤ) (h : F.Choices) := Tray.threshold p j ∧
  ((∑ i, (F.unit i).low (h i).val:ℕ):ℝ) ≤ p.δ*p.U ∧
  ((∑ i, (F.unit i).high (h i).val:ℕ):ℝ) ≤ p.δ*p.U

def scale (j : ℤ) (h : F.Choices) : ℚ :=
  if F.pass j h then (2:ℚ)^(j + ∑ i, (F.unit i).shift (h i).val) else 0

def result (j : ℤ) (h : F.Codes) (x : F.Pins) := F.all.term j (F.code h) (F.ports x)

lemma empty (j : ℤ) (x : F.Pins) (h : F.Codes) (e : h ∉ Set.range F.profile) :
    F.result j h x = 0 := by
  rw [result,Blocks.term,F.fiber]
  have miss : ¬ ∀ i, ((F.unit i).fiber (h i)).Nonempty :=
    fun t => e ⟨fun i => ⟨h i,t i⟩,rfl⟩
  obtain ⟨i,hi⟩ := not_forall.mp miss
  have a := not_ne_iff.mp (mt ((F.unit i).choice (h i) (x i)) hi)
  rw [prod_eq_zero (mem_univ i) a,Int.cast_zero,mul_zero,ite_self]

lemma output (j : ℤ) (h : F.Choices) (x : F.Pins) :
    F.result j (F.profile h) x =
    F.scale j h * ∏ i, ((F.unit i).weight (h i).val (x i):ℚ) := by
  rw [result,Blocks.term,F.fiber,Blocks.test,Blocks.keep,F.lows,F.highs,
    F.shifts,Int.cast_prod,scale,pass]
  unfold profile
  rw [ite_mul,zero_mul]

theorem retained (j : ℤ) (x : F.Pins) :
    (F.all.tray.path j (F.ports x)).kept =
      ∑ h, F.scale j h * ∏ i, ((F.unit i).weight (h i).val (x i):ℚ) := by
  rw [Blocks.expand,← F.code.sum_comp (fun h => F.all.term j h (F.ports x))]
  exact (Fintype.sum_of_injective F.profile F.inject _ (fun h => F.result j h x)
    (F.empty j x) (fun h => (F.output j h x).symm)).symm

end Fusion
end Digit

end AtgCheck.TagRoute
