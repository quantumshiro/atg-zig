import AtgCheck.ProbeEstimate

/-! The linear-work bound for the sequence of calls to the selector. Work counts records, mask slots and updates, and individual colors visited during full scans. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

namespace Masks
variable {D n r d g : ℕ}

open Ribbon Colors
variable {R B : Type} [Fintype R]

variable [Fintype B] [NeZero D]

def paintCost (F : Advice D n) (x y : R → B × Fin (space D)) [LinearOrder R] :=
  let u := Prod.snd ∘ x
  let w := Prod.snd ∘ y
  let f := Prod.fst ∘ x
  let g := Prod.fst ∘ y
  work F u w f g (Colors.paint f g (F.pick u w) (quota D))

lemma one_layer [LinearOrder R] (F : Advice D n) (e : D = 2^r) (t : n = Masks.span r)
    {x y : R → B × Fin (space D)} (a : Function.Injective x) (b : Function.Injective y) :
    paintCost F x y ≤ 69 * (Fintype.card B * space D) := by
  have z := Fintype.card_le_of_injective x a
  rw [Fintype.card_prod,Fintype.card_fin] at z
  unfold paintCost
  exact linear _ _ _ _ _ _ e z a b t

/-- Every summand can vary with the current matching. The child
capacity is four times the parent capacity, including every color. -/
inductive Trace (F : Advice D n) : ℕ → ℕ → ℕ → Prop
  | central (m : ℕ) : Trace F 0 m m
  | outer {G : Type} [Fintype G] {q a h : ℕ}
      {x y : Fin a → G × Fin (space D)} (src : Function.Injective x) (dst : Function.Injective y)
      (inner : Trace F q (4*(Fintype.card G*space D)) h) :
      Trace F (q+1) (Fintype.card G*space D) (paintCost F x y+h)

def effort : ℕ → ℕ
  | 0 => 1
  | q+1 => 69 + 4*effort q

theorem amortized {F : Advice D n} (e : D = 2^r) (t : n = Masks.span r)
    {q m v : ℕ} (h : Trace F q m v) : v ≤ effort q * m := by
  induction h with
  | central m => rw [effort,one_mul]
  | outer src dst _ ih =>
    rw [effort]
    exact (Nat.add_le_add (one_layer F e t src dst) ih).trans_eq (by ring)

def good (r : ℕ) : Advice (2^r) (Masks.span r) :=
  Classical.choice (exists_advice rfl)

end Masks

namespace Subdivision
open Ribbon AtgCheck.Probe.Dyadic

def fast (W g : ℕ) : Rule W g := (Masks.good (piece W g)).strategy

lemma string_length (W g : ℕ) :
    2*Masks.span (piece W g) ≤ 32*(g+1) := by
  have := Nat.div_le_self g (9*2^W)
  unfold Masks.span piece
  omega

theorem advised (W g : ℕ) {v : ℕ}
    (h : Masks.Trace (Masks.good (piece W g)) (levels W) (2^g) v) :
    v ≤ Masks.effort (levels W)*2^g := Masks.amortized rfl rfl h

end Subdivision

end AtgCheck.Probe
