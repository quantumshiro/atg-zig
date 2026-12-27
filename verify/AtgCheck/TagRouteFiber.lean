import AtgCheck.TagRouteBlocks

/-! A simultaneous threshold check on every histogram removes an entire fiber, independently of the word order. The remaining coefficient is an integral tensor. -/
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

namespace Blocks
open Histogram
variable (A : Blocks p)

def fiber (h : A.Code) := (univ : Finset A.Word).filter (A.hist · = h)
def weight (h : A.Code) (x : A.Input) := ∑ w ∈ A.fiber h, A.tray.sumBits w x

def test (j : ℤ) (h : A.Code) := Tray.threshold p j ∧ A.keep h
def term (j : ℤ) (h : A.Code) (x : A.Input) :=
  if A.test j h then (2:ℚ)^(j+A.shift h)*A.weight h x else 0

lemma member (j : ℤ) {h : A.Code} (x : A.Input) {w : A.Word} (hw : w ∈ A.fiber h) :
    A.tray.output j w x =
      if A.test j h then (2:ℚ)^(j+A.shift h)*A.tray.sumBits w x else 0 := by
  rw [Tray.output,test,← (mem_filter.mp hw).2,A.same,A.exponent]
  by_cases h : Tray.threshold p j ∧ A.tray.keep w <;> simp [h]

theorem expand (j : ℤ) (x : A.Input) : (A.tray.path j x).kept = ∑ h, A.term j h x := by
  rw [Tray.retained,← sum_fiberwise univ A.hist (fun w => A.tray.output j w x)]
  refine sum_congr rfl fun h _ => ?_
  change (∑ w ∈ A.fiber h, A.tray.output j w x) = _
  rw [sum_congr rfl (fun _ hw => A.member j (h:=h) x hw)]
  by_cases t : A.test j h
  · simp only [term,if_pos t,weight,Int.cast_sum,mul_sum]
  simp [term,t]

lemma tight {j : ℤ} {h : A.Code} (x : A.Input) (h0 : A.term j h x ≠ 0) :
    |((j+A.shift h:ℤ):ℝ)| ≤ p.constant*p.U := by
  have ok : A.test j h := by by_contra t; simp [term,t] at h0
  have some : (A.fiber h).Nonempty := by
    by_contra! e
    simp [term,weight,e] at h0
  obtain ⟨w,hw⟩ := some
  rw [← (mem_filter.mp hw).2,A.exponent]
  exact A.tray.tight j w ok.1

end Blocks
end Digit

end AtgCheck.TagRoute
