import AtgCheck.TagRouteLength
import AtgCheck.WireTemplates
import AtgCheck.ModularLaws

/-! Rational price tables for failed balls. One tick of slack on the input covers the optimizer grid. Three ticks on the supply side allow the same finite tables for nearby arrays, including distances leaving zero. -/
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

structure Picture (D E : Type) where
  target : D → ℕ
  links : E → ℕ

def read (h : ℕ) (x : ℝ) := ⌊h*x⌋₊ - 1

def take (B : Ball X D E) (h : ℕ) (x : D → ℝ) : Picture D E :=
  ⟨fun i => read h (x i),fun i => read h (B.length i)⟩

def length (B : Ball X D E) (x : D → ℝ) := Sum.elim x B.length
def pair (B : Ball X D E) := Sum.elim B.pair B.link

namespace Picture
variable (T : Picture D E)

def ticks := Sum.elim T.target T.links
def cap (e : D ⊕ E) := T.ticks e + 3
def raised (h : ℕ) (e : D ⊕ E) := (T.cap e:ℚ)/h

def Fits (h : ℕ) (B : Ball X D E) (x : D → ℝ) := ∀ e,
  (T.ticks e:ℝ) ≤ h*length B x e ∧ h*length B x e < T.cap e

def release (q : ℕ) (i : D) := if 0 < T.target i then q else 0
def active [Fintype D] := univ.filter fun i => 0 < T.target i
def mass [Fintype D] := ∑ i, T.target i
def budget [Fintype D] (h : ℕ) := ((T.mass:ℚ)-1)/h
def offer [Fintype D] (q : ℕ) (e : D ⊕ E) := q*(T.mass-1)/T.cap e

lemma cap_pos (e : D ⊕ E) : 0 < T.cap e := by unfold cap; omega

lemma release_le (q : ℕ) (i : D) : T.release q i ≤ q := by
  rw [release]; split <;> omega

variable {T}
lemma lower (f : T.Fits h B x) (i : D) : (T.target i:ℝ) ≤ h*x i := (f (.inl i)).1

lemma raised_lt (f : T.Fits h B x) (hh : 0 < h) (e : D ⊕ E) :
    length B x e < T.raised h e := by
  rw [raised,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,lt_div_iff₀ (by positivity),
    mul_comm]
  exact (f e).2

lemma billed (f : T.Fits h B x) (hh : 0 < h) {i : D} (pos : 0 < T.target i) :
    1/(h:ℝ) ≤ x i := by
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact le_trans (by exact_mod_cast pos) (lower f i)

end Picture

lemma read_bounds {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : 0 < h)
    (err : |x-y| ≤ 1/(h:ℝ)) : (read h y:ℝ) ≤ h*x ∧ h*x < ((read h y:ℕ):ℝ)+3 := by
  obtain ⟨a,b⟩ := abs_le.mp err
  have e : (h:ℝ)*(1/h) = 1 := mul_one_div_cancel (by positivity)
  have d := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg h)
  have g := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg h)
  have j := Nat.floor_le (show 0 ≤ (h:ℝ)*y by positivity)
  have k := Nat.lt_floor_add_one ((h:ℝ)*y)
  unfold read
  by_cases z : ⌊(h:ℝ)*y⌋₊ = 0
  · rw [z] at k ⊢
    push_cast at k ⊢
    exact ⟨by positivity,by linarith⟩
  rw [Nat.cast_sub (show 1 ≤ ⌊(h:ℝ)*y⌋₊ by omega),Nat.cast_one]
  constructor <;> linarith

lemma fits (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : 0 < h)
    (err : ∀ i, |x i-y i| ≤ 1/(h:ℝ)) : (take B h y).Fits h B x := by
  intro e
  rw [Picture.cap,Nat.cast_add,Nat.cast_ofNat]
  cases e with
  | inl i => exact read_bounds (hx i) (hy i) hh (err i)
  | inr i => exact read_bounds (B.nonneg i) (B.nonneg i) hh (by simp [length])

end Motif

end AtgCheck.TagRoute
