import AtgCheck.RoundPaths
import AtgCheck.SubstitutionDigits

/-! Digit depth, dictionary key sizes, and the outer exponent after
one substitution followed by table-wise re-expansion. -/
namespace AtgCheck.Halving.Scale
open Filter Finset
open scoped Topology
variable {h j b n m u v l k a x y z c r S N C K L : ℕ}
open Asymptotics

theorem levels (sz : 64≤unit h) (c : C≤power (unit h)) :
    C*upper h 252+1 ≤ lower h 300 := by
  let t := power (unit h)*upper h 252
  have v : 1≤t := Nat.mul_pos (positive _) (positive _)
  have b : C*upper h 252 ≤ t := Nat.mul_le_mul_right _ c
  have e : C*upper h 252+1 ≤ power 1*t := by
    rw [show power 1=2 from rfl]
    linarith only [v,b]
  apply e.trans
  simp only [t,upper,lower,product]
  apply mono
  linarith only [sz]

theorem keys (sz : 64≤unit h) (c : C≤power (unit h)) (p : n≤power (unit h))
    (amount : x≤C*n*upper h 2*upper h 252) :
    x ≤ lower h 800 := by
  apply amount.trans
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul c p)))
  simp only [upper,lower,product]
  apply mono
  linarith only [sz]

theorem dictionary (f : ℕ → ℕ) (cap : ∀ᶠ h in atTop, f h≤lower h 800) :
    (fun h => ((f h:ℝ)+2)) =o[atTop] (fun h : ℕ => (h:ℝ)) := by
  have le : ∀ᶠ h in atTop, (f h+2)*upper h 10 ≤ h := by
    filter_upwards [cap,eventually_gt_atTop 0,eventual 1] with h e pos sz
    have one : 2 ≤ lower h 800 := by
      change power 1 ≤ _
      apply mono
      linarith only [sz.1]
    have g : f h+2≤power 1*lower h 800 := by
      rw [show power 1=2 from rfl]
      linarith only [e,one]
    apply (Nat.mul_le_mul_right _ g).trans
    apply le_trans _ (bracket pos.ne').1
    simp only [upper,lower,product]
    apply mono
    linarith only [sz.1]
  have m := negligible (fun h => f h+2) id (fun _ => 0) (fun h => (h:ℝ)) 0
    (le.mono fun h hle => ⟨Nat.zero_le _,by simp [power],hle⟩)
  simpa using m

theorem shift_cap (hh : h≠0) (sz : 64≤unit h) (hc : C≤power (unit h))
    (keep : y ≤ C*S) (delta : z ≤ C*S*upper h 300) : y+z ≤ S*h := by
  have many : 1 ≤ upper h 300 := positive _
  have e : C*S ≤ C*S*upper h 300 := Nat.le_mul_of_pos_right _ many
  have lim : power 1*C*upper h 300 ≤ h := by
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc))
    apply le_trans _ (bracket hh).1
    simp only [upper,lower,product]
    apply mono
    linarith only [sz]
  rw [show power 1=2 from rfl] at lim
  linarith only [e,keep,delta,Nat.mul_le_mul_left S lim]

theorem exponent (hh : h≠0) (sz : 64≤unit h) (hc : C≤power (unit h))
    (j : ℤ) (steps : ℕ → ℕ) (count : n ≤ C*S) (keep : j.natAbs ≤ C*S)
    (choices : ∀ i<n, steps i ≤ upper h 300) :
    (j+↑(∑ i ∈ range n, steps i)).natAbs ≤ S*h := by
  have s := sum_le_sum (s:=range n) fun i t => choices i (mem_range.mp t)
  rw [sum_const,card_range,smul_eq_mul] at s
  apply (Int.natAbs_add_le ..).trans
  rw [Int.natAbs_natCast]
  exact shift_cap hh sz hc keep (s.trans (Nat.mul_le_mul_right _ count))

end AtgCheck.Halving.Scale
