import AtgCheck.HalfObserved

/-! Kernel-replayable integer certificates for the observed criterion.
The final field width is the sum over outgoing arcs, counted once. -/
namespace AtgCheck.Halving
open Finset
structure Record where
  num : ℕ
  den : ℕ
  m : ℕ
  grouped : ℕ
  remaining : ℕ
  reference : ℕ
  scale : ℕ
  blocks : ℕ
  energy : ℕ → ℕ
  corrections : ℕ → ℕ
  width : ℕ

namespace Record
variable (t : Record)

def total := t.remaining*t.m + 2*t.width

def valid : Bool := decide (
  0<t.den ∧ 0<t.scale ∧ 2*t.scale*t.remaining*t.m≤t.reference ∧
  t.width^2 ≤ t.energy t.blocks ∧
  (∀ i ∈ range t.blocks, 4*t.den^2*t.energy (i+1) ≤ t.den^2*t.energy i +
    4*t.num^2*((t.grouped*t.m)^2+t.grouped*t.corrections i)) ∧
  16*t.scale^2*t.den^2*t.energy 0 + 4^t.blocks*(16*t.scale^2*t.num^2*
    (t.blocks*(t.grouped*t.m)^2+t.grouped*∑ i ∈ range t.blocks, t.corrections i)) ≤
  4^t.blocks*t.den^2*(t.reference-2*t.scale*t.remaining*t.m)^2)

theorem accepted (e : t.valid = true) : 2*t.scale*t.total ≤ t.reference := by
  unfold valid at e
  obtain ⟨hb,hd,base,hw,step,lim⟩ := of_decide_eq_true e
  have hd' : 0<(t.scale:ℝ) := by exact_mod_cast hd
  have cost : (t.total:ℝ) ≤ (t.remaining:ℝ)*t.m + 2*Real.sqrt (t.energy t.blocks) := by
    have w : (t.width:ℝ) ≤ Real.sqrt (t.energy t.blocks) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast hw)
    rw [total]
    push_cast
    linarith
  have v : 16*(t.scale:ℝ)^2*t.den^2*t.energy 0 + 4^t.blocks*(16*(t.scale:ℝ)^2*t.num^2*
      (t.blocks*((t.grouped:ℝ)*t.m)^2+t.grouped*∑ i ∈ range t.blocks, (t.corrections i:ℝ))) ≤
      4^t.blocks*(t.den:ℝ)^2*(↑(t.reference-2*t.scale*t.remaining*t.m):ℝ)^2 := by
    exact_mod_cast lim
  rw [Nat.cast_sub base] at v
  push_cast at v
  have h := measured t.blocks (fun i => (t.energy i:ℝ)) (fun i => (t.corrections i:ℝ))
    (A:=t.num) (b:=t.den) (k:=t.grouped) (X:=t.reference) hd' (by exact_mod_cast hb)
    (by positivity) (fun _ _ => by positivity)
    (fun i hi => by exact_mod_cast step i (mem_range.mpr hi)) cost (by exact_mod_cast base)
    (by linarith only [v])
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),le_div_iff₀ hd'] at h
  have g : 2*(t.scale:ℝ)*t.total ≤ t.reference := by linarith only [h]
  exact_mod_cast g

end Record
end AtgCheck.Halving
