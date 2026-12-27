import AtgCheck.TagRouteToken

/-! The ordinary code reserves two flag bits and the ceiling of the real alphabet bound. High and low letters pay separately for their additional payload. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Codes
variable {q s h m : ℕ} {C : ℝ}

def fee (C : ℝ) (h : ℕ) := 1/(4*C*h)

lemma fee_pos (c : 1 ≤ C) (a : 0 < h) : 0 < fee C h := by
  have b := zero_lt_one.trans_le c
  unfold fee
  positivity

lemma fee_le (c : 1 ≤ C) (a : 0 < h) : fee C h ≤ 1 := by
  have e : 1 ≤ (h:ℝ) := by exact_mod_cast a
  rw [fee,div_le_one (by positivity)]
  linarith only [one_le_mul_of_one_le_of_one_le c e]

def base (m : ℕ) (ρ : ℝ) := ⌈ρ*m⌉₊+2

lemma room (a : 0 < ρ) (m : ℕ) :
    (base m ρ:ℝ) ≤ ρ*m + 3 := by
  rw [base,Nat.cast_add,Nat.cast_ofNat]
  linarith only [Nat.ceil_lt_add_one (show 0 ≤ ρ*m by positivity)]

lemma eventual (c : 1 ≤ C) (a : 0 < h) :
    ∀ᶠ m : ℕ in atTop, C*base m (fee C h) ≤ m/(2*(h:ℝ)) := by
  have d := zero_lt_one.trans_le c
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (12*C*h))] with m e
  refine (mul_le_mul_of_nonneg_left (room (fee_pos c a) m) d.le).trans ?_
  unfold fee
  field_simp
  linarith

abbrev Word (m : ℕ) := Fin m → Bool

lemma encode [Fintype I] (u : Fintype.card I ≤ 2^m) : Nonempty (I ↪ Word m) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa [Word] using u

lemma ordinary [Fintype I] (u : (Fintype.card I:ℝ) ≤ 2^(ρ*m)) :
    Nonempty (I ↪ Word ⌈ρ*m⌉₊) := by
  apply encode
  have e := u.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (Nat.le_ceil (ρ*m)))
  rw [Real.rpow_natCast] at e
  exact_mod_cast e

lemma bill (hq : 0 < q) (c : C*base m ρ ≤ m/(2*(h:ℝ))) :
    C*base m ρ ≤ (q:ℝ)*m/(2*h) := by
  have e : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  exact c.trans (div_le_div_of_nonneg_right
    (le_mul_of_one_le_left (by positivity) e) (by positivity))

end Codes

end AtgCheck.TagRoute
