import AtgCheck.TagRouteRatio
import Mathlib.Algebra.Order.Floor.Semifield

/-! One uniform integer q suffices for all alternatives. The demanded length exceeds the supply length by at least q/h. The tick construction yields the paper's floor at the raised rational prices exactly. -/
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

def bill (T : Picture D E) (x : D → ℝ) :=
  ∑ i, if 0 < T.target i then x i else 0

def value (T : Picture D E) (q : ℕ) (x : D → ℝ) := ∑ i, T.release q i*x i

lemma value_eq (T : Picture D E) (q : ℕ) (x : D → ℝ) : T.value q x = q*T.bill x := by
  rw [value,bill,mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  by_cases g : 0 < T.target i <;> simp [release,g]

lemma bill_le (T : Picture D E) (hx : 0 ≤ x) :
    T.bill x ≤ ∑ i, x i :=
  sum_le_sum fun i _ => by split; exact le_rfl; exact hx i

lemma floor_mass (a : T.Fits h B x) :
    (T.mass:ℝ) ≤ h*T.bill x := by
  rw [mass,Nat.cast_sum,bill,mul_sum]
  refine sum_le_sum (fun i _ => ?_)
  by_cases g : 0 < T.target i
  · rw [if_pos g]; exact lower a i
  simp [Nat.eq_zero_of_not_pos g]

lemma strict (f : T.Failed B h) (a : T.Fits h B x) :
    0 < T.budget h ∧ (T.budget h:ℝ) < T.bill x := by
  have u : 1 < T.mass := by linarith [f.mass]
  have e := f.pos
  constructor
  · rw [budget]
    exact div_pos (sub_pos.mpr (by exact_mod_cast u)) (by positivity)
  rw [budget,Rat.cast_div,Rat.cast_sub,Rat.cast_natCast,Rat.cast_natCast,Rat.cast_one,
    div_lt_iff₀ (by positivity)]
  linarith only [floor_mass a]

lemma exact_offer (f : T.Failed B h) (q : ℕ) (e : D ⊕ E) :
    T.offer q e = ⌊(q:ℚ)*T.budget h/T.raised h e⌋₊ := by
  have a : 1 ≤ T.mass := by linarith [f.mass]
  have b := f.pos
  rw [offer,← Nat.floor_div_eq_div (K:=ℚ),budget,raised,Nat.cast_mul,Nat.cast_sub a,
    Nat.cast_one]
  congr 1
  field_simp

lemma bounds (f : T.Failed B h) {e : D ⊕ E} (large : T.cap e ≤ q) :
    q*((T.mass:ℝ)-2) ≤ T.offer q e * (T.cap e:ℝ) ∧
      T.offer q e * (T.cap e:ℝ) ≤ q*((T.mass:ℝ)-1) := by
  have a := Nat.div_mul_le_self (q*(T.mass-1)) (T.cap e)
  have b := Nat.mod_lt (q*(T.mass-1)) (T.cap_pos e)
  have c := Nat.mod_add_div (q*(T.mass-1)) (T.cap e)
  rw [mul_comm (T.cap e)] at c
  have d : (q:ℝ)*(↑(T.mass-1:ℕ)) <
      T.offer q e * (T.cap e:ℝ) + q := by
    rw [offer]
    exact_mod_cast (show q*(T.mass-1) < q*(T.mass-1)/T.cap e * T.cap e + q by omega)
  have g : T.offer q e * (T.cap e:ℝ) ≤ q*(↑(T.mass-1:ℕ):ℝ) := by
    rw [offer]
    exact_mod_cast a
  rw [Nat.cast_sub (show 1 ≤ T.mass by linarith [f.mass]),Nat.cast_one] at d g
  exact ⟨by linarith,g⟩

theorem savings (f : T.Failed B h) (a : T.Fits h B x)
    {e : D ⊕ E} (large : T.cap e ≤ q) :
    (T.offer q e:ℝ)*length B x e + q/(h:ℝ) ≤ T.value q x := by
  have h' : 0 < (h:ℝ) := by exact_mod_cast f.pos
  have d := (bounds f large).2
  rw [value_eq,← sub_le_sub_iff_right ((T.offer q e:ℝ)*length B x e),add_sub_cancel_left,
    div_le_iff₀ h']
  linarith only [d,mul_le_mul_of_nonneg_left (floor_mass a) (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_left (a e).2.le (Nat.cast_nonneg (T.offer q e))]

end Picture
end Motif

end AtgCheck.TagRoute
