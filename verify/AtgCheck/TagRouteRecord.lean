import AtgCheck.TagRouteMeter

/-! Encode each counter on b bits. Signed step increments split into two nonnegative counters. An admissible volume contributes at most 2h bits per field beyond a fixed offset. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Meter
variable (R : Meter l) {b : ℕ}

def small (b : ℕ) :=
  (∀ i, (R.step i).natAbs < 2^b ∧ R.low i < 2^b ∧ R.high i < 2^b) ∧
  R.gross < 2^b ∧ R.cross < 2^b ∧ R.short < 2^b ∧ R.enabled < 2^b

abbrev Four (b : ℕ) := Fin (2^b) × Fin (2^b) × Fin (2^b) × Fin (2^b)
abbrev Packet (l b : ℕ) := (Fin l → Four b) × Four b

def pack (h : R.small b) : Packet l b :=
  ⟨fun i => ⟨⟨(R.step i).toNat,by have := (h.1 i).1; omega⟩,
    ⟨(-R.step i).toNat,by have := (h.1 i).1; omega⟩,
    ⟨R.low i,(h.1 i).2.1⟩,⟨R.high i,(h.1 i).2.2⟩⟩,
    ⟨R.gross,h.2.1⟩,⟨R.cross,h.2.2.1⟩,⟨R.short,h.2.2.2.1⟩,⟨R.enabled,h.2.2.2.2⟩⟩

def read (r : Packet l b) : Meter l where
  step i := ↑(r.1 i).1.val - ↑(r.1 i).2.1.val
  low i := (r.1 i).2.2.1
  high i := (r.1 i).2.2.2
  gross := r.2.1
  cross := r.2.2.1
  short := r.2.2.2.1
  enabled := r.2.2.2.2

theorem roundTrip (h : R.small b) : read (R.pack h) = R := by
  have a : (fun i => ((R.step i).toNat : ℤ) - ((-R.step i).toNat : ℤ)) = R.step :=
    funext fun _ => by omega
  simp only [read,pack,a]

lemma bits (l b : ℕ) :
    Fintype.card (Packet l b) = 2^(4*(l+1)*b) := by
  simp [Packet,Four,← pow_add,← pow_mul]
  ring

lemma size_bound {u b₀ h z : ℕ} (volume : u ≤ (2^h)^2)
    (offset : z < 2^b₀) : z*u < 2^(b₀+2*h) := by
  rw [pow_add,mul_comm 2 h,pow_mul]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ volume)
    (Nat.mul_lt_mul_of_pos_right offset (by positivity))

end Meter

end AtgCheck.TagRoute
