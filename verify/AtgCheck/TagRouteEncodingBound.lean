import AtgCheck.TagRouteEvolve

/-! Injective structural buffers bound the entire path budget, including when signs are first grouped by cut state. There is no requirement that grouped coefficients have norm one. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

structure Encoding (J : Type) (a : J → ℤ) (bits : ℕ) where
  Walk : Type
  [finite : Fintype Walk]
  owner : Walk → J
  sign : Walk → ℤ
  unit (w : Walk) : |sign w| ≤ 1
  group (j : J) : a j = ∑ w ∈ univ.filter (owner · = j), sign w
  trace : Walk → Fin bits → Bool
  recover : Function.Injective trace

attribute [instance] Encoding.finite

namespace Encoding
variable {a : J → ℤ} (Q : Encoding J a n)
include Q

theorem paths : Fintype.card Q.Walk ≤ 2^n := by
  simpa using Fintype.card_le_of_injective Q.trace Q.recover

lemma mass [Fintype J] : (∑ i, |a i|) ≤ (↑(2^n:ℕ):ℤ) := by
  have eq := sum_fiberwise univ Q.owner (fun w => |Q.sign w|)
  refine le_trans ?_ (le_trans eq.le ?_)
  · exact sum_le_sum fun i _ => by rw [Q.group]; exact abs_sum_le_sum_abs ..
  apply (sum_le_card_nsmul _ _ 1 fun w _ => Q.unit w).trans
  simpa using Int.ofNat_le.mpr Q.paths

theorem budget [Fintype J] (h : (n:ℝ) ≤ x) : (∑ i, |(a i:ℝ)|) ≤ 2^x :=
  (show (∑ i, |(a i:ℝ)|) ≤ 2^n by exact_mod_cast Q.mass).trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le (x:=2) (by norm_num) h)

end Encoding

namespace Digit
open Templates Substitution
variable {p : Parameters}

namespace Stage.Action
variable [Fintype I] {Y : I → Type} {S : Stage p Y l} (A : S.Action)

lemma admitted (digits : (n:ℝ) ≤ p.b*p.U)
    (enc : ∀ x, Encoding A.Paths (fun a => A.data a x) n) : A.admits :=
  fun x => (enc x).budget digits

end Stage.Action
end Digit

end AtgCheck.TagRoute
