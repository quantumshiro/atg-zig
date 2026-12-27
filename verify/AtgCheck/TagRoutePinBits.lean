import AtgCheck.TagRouteProcess

/-! Exact incidence counts. Freeing a tag call exposes 2nw data bits and ng tag bits. The catalyst ends and a switch flag are separate. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Call
open Digit Substitution
variable [Fintype I] [Fintype J] {p : Parameters}
  {g w cost B j r : ℕ} {Z : Type}

def coordinates {W K : Type} : Call I W K ≃
    (I → I) × (I → W) × (I → W) × (K → Bool) × (K → Bool) :=
  ⟨fun x => (x.tag,x.input,x.output,x.left,x.right),
    fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2⟩,
    fun _ => rfl,fun _ => rfl⟩

instance {W K : Type} [Fintype W] [Fintype K] : Fintype (Call I W K) :=
  Fintype.ofEquiv _ coordinates.symm

def pins (g w b : ℕ) := 2*2^g*w + 2^g*g + 2*b

lemma card [Fintype Z] (g w : ℕ) :
    Fintype.card (Packet g w Z) = 2^pins g w (Fintype.card Z) := by
  rw [Fintype.card_congr coordinates]
  simp only [Bits,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    ← pow_mul,← pow_add,pins]
  congr 1
  ring

lemma cap (g w b : ℕ) (p : g ≤ w) :
    pins g w b ≤ 3*(2^g*w)+2*b := by
  unfold pins
  linarith only [Nat.mul_le_mul_left (2^g) p]

lemma switchPins (g w : ℕ) (p : g ≤ w) (a : 0 < w) :
    pins g w 0 + 1 ≤ 4*(2^g*w) := by
  have e : 1 ≤ 2^g*w := Nat.mul_pos (by positivity) a
  linarith only [cap g w 0 p,e]

lemma addressPins [Fintype Z] (g w q : ℕ) (p : g ≤ w)
    (h : Fintype.card Z = q*(2^g*w)) :
    Fintype.card (J → Packet g w Z) ≤ 2^((3+2*q)*size J g w) := by
  rw [Fintype.card_fun,card,h,← pow_mul]
  refine Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_right _ (cap g w _ p)).trans_eq ?_)
  unfold size
  ring

end Call

end AtgCheck.TagRoute
