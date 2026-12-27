import AtgCheck.TagRouteDominance

/-! Recover actual integer supply widths from membership of a template row in a power of the finite alternatives. Zero passes and a single selected pair have canonical allocations. -/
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

def cables (B : Ball X D E) (e : D ⊕ E) (b : Bool) :=
  if b then (pair B e).2 else (pair B e).1

def parcel (T : Picture D E) (q : ℕ) (e : D ⊕ E) : D ⊕ E → ℕ :=
  Pi.single e (T.offer q e)

def options (T : Picture D E) (B : Ball X D E) (q : ℕ) :=
  Set.range fun e => Stamp.bundle (supply B e) (T.stock q e)

lemma one_edge (T : Picture D E) (B : Ball X D E) (q : ℕ) (e : D ⊕ E) :
    Stamp.bundle (cables B) (T.parcel q e) =
      Stamp.bundle (supply B e) (T.stock q e) := by
  rw [Stamp.bundle,Stamp.bundle,Fintype.prod_eq_single e]
  · simp only [Fintype.prod_unique,parcel,Pi.single_eq_same]; rfl
  intro i a
  rw [parcel,Pi.single_eq_of_ne a,pow_zero]

inductive Packed (T : Picture D E) (q : ℕ) : ℕ → (D ⊕ E → ℕ) → Prop
  | none : Packed T q 0 0
  | more {n v} : Packed T q n v → (e : D ⊕ E) → Packed T q (n+1) (v+T.parcel q e)

lemma allocation {a : Obj ℚ X} (u : a ∈ (T.options B q)^n) :
    ∃ v, T.Packed q n v ∧ Stamp.bundle (cables B) v = a := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero] at u
    exact ⟨0,.none,(Stamp.bundle_zero _).trans (show a = 1 from u).symm⟩
  | succ n ih =>
    rw [pow_succ] at u
    obtain ⟨b,h,_,⟨e,rfl⟩,rfl⟩ := u
    obtain ⟨v,r,rfl⟩ := ih h
    exact ⟨_,.more r e,by rw [Stamp.bundle_add,one_edge]⟩

def travel (B : Ball X D E) (x : D → ℝ) (v : D ⊕ E → ℕ) :=
  ∑ i, v i * length B x i

variable {v : D ⊕ E → ℕ}

lemma Packed.travel (u : T.Packed q n v) (f : T.Failed B h)
    (a : T.Fits h B x) (large : ∀ i, T.cap i ≤ q) :
    Picture.travel B x v + (q:ℝ)*n/h ≤ n*T.value q x := by
  induction u with
  | none => simp [Picture.travel]
  | @more n w r e ih =>
    rw [Picture.travel] at *
    simp only [Pi.add_apply,Nat.cast_add,add_mul,sum_add_distrib]
    rw [Fintype.sum_eq_single e (f:=fun i => (T.parcel q e i:ℝ) * length B x i)]
    · rw [parcel,Pi.single_eq_same,Nat.cast_one,mul_add,mul_one,add_div]
      linarith only [ih,savings f a (large e)]
    intro i b
    rw [parcel,Pi.single_eq_of_ne b,Nat.cast_zero,zero_mul]

omit [Fintype E] in
lemma Packed.bits (u : T.Packed q n v) (i : D ⊕ E) : v i ≤ q*T.mass*n := by
  induction u with
  | none => simp
  | @more n w r e ih =>
    rw [Pi.add_apply,Nat.mul_succ]
    refine Nat.add_le_add ih ?_
    by_cases a : i=e
    · rw [a,parcel,Pi.single_eq_same,offer]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    rw [parcel,Pi.single_eq_of_ne a]
    exact Nat.zero_le _

end Picture
end Motif

end AtgCheck.TagRoute
