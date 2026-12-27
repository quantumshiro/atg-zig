import AtgCheck.TagRouteWidths

/-! The normalized modular comparison, first at rational raised lengths and then for the integer binary bundles actually submitted to Lemma 5.10. -/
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

def distance (B : Ball X D E) (p : Price ℚ X) := fun i => Ball.span p (B.pair i)

variable [Fintype X] [Nonempty X] {e : D ⊕ E}

theorem Best.rational (a : T.Best B p e) (f : T.Failed B h)
    (normalized : p.width id = 1) :
    T.bill (distance B p) < (T.budget h:ℝ) * (Ball.span p (pair B e)/T.raised h e) := by
  have s := a.positive normalized
  have hh := f.pos
  have d := T.cap_pos e
  refine (T.bill_le (x:=distance B p) (fun i => p.d_nonneg ..)).trans_lt
    ((a.bound f normalized).trans_le ?_)
  have t := (mul_le_mul_of_nonneg_right (show (T.mass:ℝ)-2 ≤ T.mass-1 by linarith) s.le)
  refine t.trans_eq ?_
  rw [budget,raised,rate]
  push_cast
  field_simp

theorem Best.comparison (a : T.Best B p e) (f : T.Failed B h)
    (normalized : p.width id = 1) (large : T.cap e ≤ q) :
    T.value q (distance B p) ≤ T.offer q e * Ball.span p (pair B e) := by
  rw [value_eq]
  have z := (T.bill_le (x:=distance B p)
    (fun i => p.d_nonneg ..)).trans (a.bound f normalized).le
  have d := mul_le_mul_of_nonneg_right (bounds f large).1 (a.positive normalized).le
  refine (mul_le_mul_of_nonneg_left z (Nat.cast_nonneg q)).trans ?_
  rw [← mul_assoc]
  refine d.trans_eq ?_
  have hd := T.cap_pos e
  rw [rate]
  field_simp

def edge (B : Ball X D E) (i : D) (b : Bool) :=
  if b then (B.pair i).2 else (B.pair i).1

def supply (B : Ball X D E) (e : D ⊕ E) (_ : Unit) (b : Bool) :=
  if b then (pair B e).2 else (pair B e).1

def stock (T : Picture D E) (q : ℕ) (e : D ⊕ E) (_ : Unit) := T.offer q e

variable [Fintype E]
open TensorRate

omit [Nonempty X] in
theorem spectral [Nontrivial X] (f : T.Failed B h) (large : ∀ e, T.cap e ≤ q)
    (φ : Point ℚ X) (m : φ.Modular) :
    ∃ e, φ (Stamp.bundle (edge B) (T.release q)) ≤
      φ (Stamp.bundle (supply B e) (T.stock q e)) := by
  obtain ⟨p,n,hp⟩ := (MenuPoint.normalized φ).mp m
  obtain ⟨e,a⟩ := f.best p
  refine ⟨e,?_⟩
  rw [← hp,← hp,p.ρ_of (Stamp.bundle_ne _ _),p.ρ_of (Stamp.bundle_ne _ _),
    Stamp.bundle_price,Stamp.bundle_price]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  simpa only [Stamp.tariff, Fintype.sum_unique, Stamp.distOn,edge,supply,stock,
    Bool.false_eq_true, if_false,if_true,value,distance,Ball.span] using
    a.comparison f n (large e)

end Picture
end Motif

end AtgCheck.TagRoute
