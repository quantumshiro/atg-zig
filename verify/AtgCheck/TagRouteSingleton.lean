import AtgCheck.TagRouteLocal

/-! A singleton ball contracts its demand tensor locally, without wires, scalar or correction. The zero-dimensional ambient case never requires a connected nonsingleton normalization. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Motif
local instance : Laws := Laws.hwAssembled
variable {D E : Type} {B : Ball X D E} {x y : D → ℝ} {h q : ℕ}

open Picture
variable [Fintype X] [Fintype D] [Fintype E]
  {s m H L : ℕ} {C : ℝ}

namespace Singleton

omit [Fintype D] [Fintype E] in
lemma simple [Nonempty X] [Subsingleton X] (T : Picture D E) (B : Ball X D E) (q m : ℕ) :
    Templates.Simple (T.ports B q m) (T.task q m) := by
  obtain ⟨v⟩ := ‹Nonempty X›
  refine ⟨fun _ => T.task q m,?_,fun _ => Picture.coeff,fun y => ?_⟩
  · intro i x y e
    refine congrArg _ ((T.ports B q m).separate fun j => ?_)
    rw [Subsingleton.elim j i]
    exact e
  exact (Fintype.prod_eq_single (f:=fun _ => T.task q m y) v (fun j h => (h (Subsingleton.elim j v)).elim)).symm

def localMove (T : Picture D E) (k : ℕ) : Move D E :=
  ⟨T.release k,0,0,0,0⟩

omit [Fintype X] in
lemma paid {T : Picture D E} (f : T.Failed B h) (a : T.Fits h B x) (k : ℕ) :
    Saves (localMove T k) B x h s k C := by
  refine ⟨T.release_le _,fun _ => Nat.zero_le _,fun i e => ?_,?_,Nat.zero_le _,Nat.zero_le _⟩
  · exact billed a f.pos (of_not_not (fun g => e (if_neg g)))
  change Picture.travel B x 0+C*(0:ℕ)+_ ≤ T.value k x
  rw [value_eq]
  simp only [travel,Pi.zero_apply,Nat.cast_zero,zero_mul,sum_const_zero,mul_zero,add_zero,
    zero_add]
  have hh := f.pos
  rw [div_le_iff₀ (by positivity)]
  have g : 1 ≤ h*T.bill x :=
    le_trans (show 1 ≤ (T.mass:ℝ) by exact_mod_cast (show 1 ≤ T.mass by linarith [f.mass]))
      (floor_mass a)
  linarith only [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg k),Nat.cast_nonneg (α:=ℝ) k]

end Singleton
end Motif

end AtgCheck.TagRoute
