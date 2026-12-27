import AtgCheck.TagRouteCell

/-! Sections 11 and 13. Each external pin assignment contains tags, two data lists and the two ends of all reserve wires. The simultaneous permutation expansion is exact even on invalid tags. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

structure Call (I W K : Type) where
  tag : I → I
  input : I → W
  output : I → W
  left : K → Bool
  right : K → Bool

namespace Call
variable {W K : Type} (a : Call I W K)

def reserve := if a.left = a.right then (1:ℤ) else 0
def value := Tag.entry a.tag a.input a.output * a.reserve

def fixed (e : Equiv.Perm I) :=
  if a.tag = e ∧ ∀ i, a.output i = a.input (e i) then a.reserve else 0

lemma sign : a.value = 0 ∨ a.value = 1 := by
  simp only [value,Tag.entry,reserve]
  split_ifs <;> simp

variable [Fintype I]

lemma addressed : ∑ e, a.fixed e = a.value := by
  by_cases v : Tag.Valid a.tag a.input a.output
  · let τ := Equiv.ofBijective a.tag v.1
    rw [value,Tag.entry,if_pos v,one_mul,Fintype.sum_eq_single τ]
    · exact if_pos ⟨rfl,v.2⟩
    intro e ne
    exact if_neg fun h => ne (Equiv.ext fun i => congrFun h.1.symm i)
  rw [value,Tag.entry,if_neg v,zero_mul]
  refine sum_eq_zero fun e _ => if_neg fun h => v ?_
  rw [h.1]
  exact ⟨e.bijective,h.2⟩

variable [Fintype J]
omit [Fintype I] in
def product (b : J → Call I W K) := ∏ i, (b i).value

theorem pin (b : J → Call I W K) :
    product b = ∑ e : J → Equiv.Perm I, ∏ i, (b i).fixed (e i) := by
  simp only [product,← addressed,Fintype.prod_sum]

end Call

end AtgCheck.TagRoute
