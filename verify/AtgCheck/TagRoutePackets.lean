import AtgCheck.TagRouteGrid

/-! Integer packets from cumulative rounding. Both the data and restoration meshes deliver the exact total, even for odd widths and a partially withheld first packet. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Mesh
variable {m w j : ℕ}

def prefixBits (m j p : ℕ) := ⌊(j:ℝ)*p/m⌋₊

def packet (m j p : ℕ) := prefixBits m (j+1) p - prefixBits m j p

lemma mono (m j p : ℕ) : prefixBits m j p ≤ prefixBits m (j+1) p :=
  Nat.floor_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))

lemma advance (m j p : ℕ) : prefixBits m j p + packet m j p = prefixBits m (j+1) p :=
  Nat.add_sub_of_le (mono ..)

lemma telescope (m r p : ℕ) :
    prefixBits m r p + ∑ j ∈ range w, packet m (r+j) p = prefixBits m (r+w) p := by
  induction w with
  | zero => simp
  | succ n h => rw [sum_range_succ,← add_assoc,h,← Nat.add_assoc,advance]

lemma zero (m p : ℕ) : prefixBits m 0 p = 0 := by simp [prefixBits]

lemma end_point (p : ℕ) (hm : 0 < m) : prefixBits m m p = p := by
  unfold prefixBits
  rw [mul_comm,mul_div_cancel_right₀ _ (by positivity),Nat.floor_natCast]

lemma release (p : ℕ) (hm : 0 < m) : ∑ j ∈ range m, packet m j p = p := by
  simpa [zero,end_point _ hm] using telescope (w:=m) m 0 p

lemma restore (p : ℕ) (hm : 0 < m) :
    prefixBits (2*m) m p + ∑ j ∈ range m, packet (2*m) (m+j) p = p := by
  rw [telescope,← two_mul,end_point _ (by positivity)]

lemma envelope (m j p : ℕ) :
    (prefixBits m j p : ℝ) ≤ (j:ℝ)*p/m ∧
      (j:ℝ)*p/m < (prefixBits m j p : ℝ)+1 :=
  ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩

lemma held (p : ℕ) (hm : 0 < m) : (prefixBits (2*m) m p : ℝ) ≤ (p:ℝ)/2 := by
  refine (envelope ..).1.trans_eq ?_
  push_cast
  field_simp

lemma near (m j p : ℕ) (hw : 0 < w) :
    |(packet m j p : ℝ)/w - 1/(m:ℝ)*((p:ℝ)/w)| ≤ 1/(w:ℝ) := by
  obtain ⟨a,b⟩ := envelope m j p
  obtain ⟨c,d⟩ := envelope m (j+1) p
  have e := congrArg (Nat.cast : ℕ → ℝ) (advance m j p)
  push_cast at c d e
  rw [add_mul,one_mul,add_div] at c d
  rw [← mul_div_assoc,one_div,inv_mul_eq_div,← sub_div,abs_div,
    abs_of_nonneg (show 0 ≤ (w:ℝ) by positivity)]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (by positivity)

end Mesh

end AtgCheck.TagRoute
