import AtgCheck.TagRouteDigits

/-! Induction over all stable radix passes. Relative order of equal keys is preserved throughout, with no assumption on the number or placement of the dummy slots. -/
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

namespace Iteration
variable (p : 0 < q) (t : 0 < b) (s : 0 < r) (key : Fin n → ℕ)

lemma tranche (i : Fin n) (j : ℕ) :
    key i % r^(j+1) = key i % r^j + r^j*(digit s key j i).val := by
  have a := Nat.mod_add_div (key i % (r^j*r)) (r^j)
  rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod,← pow_succ] at a
  exact a.symm

lemma progress (j : ℕ) {i e : Fin n}
    (a : key i % r^j < key e % r^j ∨ key i % r^j = key e % r^j ∧ i < e) :
    index p t s key j i < index p t s key j e := by
  induction j with
  | zero =>
    simp [Nat.mod_one] at a
    exact a
  | succ j ih =>
    rw [tranche s key i j,tranche s key e j] at a
    rcases lt_trichotomy (digit s key j i) (digit s key j e) with u|u|u
    · exact first p t s key j (index p t s key j) u
    · apply stable p t s key j (index p t s key j) u
      apply ih
      rw [u] at a
      exact a.imp (fun h => Nat.lt_of_add_lt_add_right h) (fun h => ⟨Nat.add_right_cancel h.1,h.2⟩)
    have d := Nat.mul_le_mul_left (r^j)
      (show (digit s key j e).val + 1 ≤ (digit s key j i).val from u)
    rw [Nat.mul_add,Nat.mul_one] at d
    have z := Nat.mod_lt (key e) (pow_pos s j)
    have y := Nat.zero_le (key i % r^j)
    omega

theorem sorted (j : ℕ) (range : ∀ i, key i < r^j) {i e : Fin n}
    (a : key i < key e ∨ key i = key e ∧ i < e) :
    index p t s key j i < index p t s key j e := by
  apply progress
  rwa [Nat.mod_eq_of_lt (range i),Nat.mod_eq_of_lt (range e)]

end Iteration
end Radix

end AtgCheck.TagRoute
