import AtgCheck.TagRouteAllocation

/-! The abstract stock object of an ordinary digit row can be replaced by its actual product of binary bundle wires. Locality and signed entries are preserved under the sitewise coordinate equivalence. -/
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

namespace Picture
variable [Fintype D] {T : Picture D E} {p : Price ℚ X}

variable [Fintype E]
open scoped Pointwise

open Templates Paper
variable [Fintype X] {Y Z : Type} {L : Tensor.Layout X Y} {A : Tensor.Layout X Z}

def applyIso {I : Type} {M : Tensor.Layout X I} (a : Maps A L) (e : I ≃ Z)
    (he : M.Local A e) : Maps M L where
  entry s y x := a.entry s (e y) x
  site s _ _ _ _ hy hx := a.site s _ _ _ _ (he s hy) hx

omit [Fintype D] [Fintype E] [Fintype X] in
lemma signed_iso {I : Type} {M : Tensor.Layout X I} (a : Maps A L) (e : I ≃ Z)
    (he : M.Local A e) (g : a.Signed) : (applyIso a e he).Signed :=
  fun _ _ _ => g _ _ _

omit [Fintype D] [Fintype E] in
lemma run_iso [Fintype Z] {I : Type} [Fintype I] {M : Tensor.Layout X I}
    (a : Maps A L) (e : I ≃ Z) (he : M.Local A e) {f : I → ℚ} {g : Z → ℚ}
    (v : ∀ i, f i = g (e i)) : (applyIso a e he).run f = a.run g := by
  ext x
  simp only [Maps.run,applyIso,v]
  exact e.sum_comp (fun z => g z * ∏ s, a.entry s z x)

def Uses (T : Picture D E) (B : Ball X D E) (q n : ℕ)
    (L : Tensor.Layout X Y) (x : Y → ℚ) (v : D ⊕ E → ℕ) :=
  T.Packed q n v ∧ ∃ a : Paper.Maps (Stamp.rim (cables B) v) L,
    a.Signed ∧ a.run Stamp.ask = x

theorem route {g : Y → ℚ} {r : ℕ}
    (a : Row (T.options B q) r n L g) :
    ∃ v, T.Uses B q n L g v := by
  obtain ⟨Z,_,M,t,b,s,hb,rfl⟩ := a
  obtain ⟨v,hv,e⟩ := allocation s.1
  have eq := (Stamp.kit_obj _ _).trans e
  have nz : (Stamp.kit (cables B) v).obj ≠ 0 :=
    (Stamp.kit_obj _ _).trans_ne (Stamp.bundle_ne _ _)
  rcases Raw.obj_eq.mp eq with ⟨i,hi,g⟩ | h
  · let j : Stamp.Pins v ≃ Z := i
    have h : (Stamp.rim (cables B) v).Local M j := hi
    exact ⟨v,hv,applyIso b j h,signed_iso b j h hb,run_iso b j h g⟩
  exact (nz (Raw.obj_zero.mpr h.1)).elim

end Picture
end Motif

end AtgCheck.TagRoute
