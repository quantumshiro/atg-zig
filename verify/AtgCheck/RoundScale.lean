import AtgCheck.HalfCycle

/-! Integer exponents for the large-size bounds in §10. One unit of
scale is one thousandth of the logarithm of h, rounded down. -/
namespace AtgCheck.Halving.Scale
open Filter Finset
open scoped Topology
variable {h j b n m u v l k a x y z c r S N C K L : ℕ}

def level (h : ℕ) := Nat.log 2 h
def unit (h : ℕ) := level h / 1000
def power (n : ℕ) : ℕ := 2^n
def bundle (h : ℕ) := power (level h / 4)
def high (h : ℕ) := power (level h / 20)
def lower (h j : ℕ) := power (j*unit h)
def upper (h j : ℕ) := power (j*(unit h+1))

lemma mono (hn : n ≤ m) : power n ≤ power m := Nat.pow_le_pow_right (by decide) hn
lemma positive (n) : 0 < power n := Nat.pow_pos (by decide)
lemma product (u v) : power u * power v = power (u+v) := (pow_add ..).symm
lemma scaled (u v) : power u ^ v = power (u*v) := (pow_mul ..).symm

theorem bracket (hh : h≠0) : lower h 1000 ≤ h ∧ h < upper h 1000 := by
  have t := Nat.pow_log_le_self 2 hh
  have s := Nat.lt_pow_succ_log_self (by decide : 1<2) h
  refine ⟨(mono ?_).trans t,s.trans_le (mono ?_)⟩ <;> unfold unit level <;> omega

theorem roots (hh : h≠0) (j : ℕ) :
    lower h j ^ 1000 ≤ h^j ∧ h^j ≤ upper h j ^ 1000 := by
  obtain ⟨a,b⟩ := bracket hh
  constructor
  · refine le_trans ?_ (Nat.pow_le_pow_left a j)
    rw [lower,lower,scaled,scaled]
    apply mono
    exact le_of_eq (by ring)
  · refine le_trans (Nat.pow_le_pow_left b.le j) ?_
    rw [upper,upper,scaled,scaled]
    apply mono
    exact le_of_eq (by ring)

theorem approximations (h : ℕ) :
    lower h 250 ≤ bundle h ∧ bundle h ≤ upper h 250 ∧
    lower h 50 ≤ high h ∧ high h ≤ upper h 50 := by
  refine ⟨mono ?_,mono ?_,mono ?_,mono ?_⟩ <;> unfold unit <;> omega

theorem large : Tendsto unit atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (2^(1000*k))] with h hh
  have q := Nat.le_log_of_pow_le (by decide : 1<2) hh
  unfold unit level
  omega

theorem eventual (C : ℕ) : ∀ᶠ h in atTop, 64≤unit h ∧ C≤power (unit h) := by
  filter_upwards [large.eventually (eventually_ge_atTop (max 64 C))] with h e
  exact ⟨(le_max_left ..).trans e,
    ((le_max_right ..).trans e).trans (Nat.lt_two_pow_self.le)⟩

end AtgCheck.Halving.Scale
