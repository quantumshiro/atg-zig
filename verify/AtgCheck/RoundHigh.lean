import AtgCheck.RoundGrowth

/-! The high indices lost in the early rounds do not exhaust the
available coordinates. Initial high domains and within-table bundles
fit the same power-of-two lane width. -/
namespace AtgCheck.Halving.Scale
open Filter Finset
open scoped Topology
variable {h j b n m u v l k a x y z c r S N C K L : ℕ}

theorem budget (h : ℕ) : level h /20 + level h /4 ≤ level h := by omega

theorem enough_bits (b : N≤rounds h L) (initial : x≤N*L) :
    49*unit h + x ≤ level h / 20 := by
  have t:=round_limit b
  have q : 1000*unit h ≤ level h := Nat.mul_div_le _ _
  omega

theorem remaining (b : N≤rounds h L) (lost : x≤N*L) :
    lower h 49 ≤ high h / power x := by
  rw [Nat.le_div_iff_mul_le (positive _),lower,product]
  exact mono (enough_bits b lost)

theorem usable (b : N≤rounds h L) (i : n<N) (lost : x≤n*L) :
    power L ≤ high h / power x := by
  have t := enough_bits b
    (show L+x≤N*L by
      have e := Nat.mul_le_mul_right L i
      rw [Nat.succ_mul] at e
      omega)
  rw [Nat.le_div_iff_mul_le (positive _),product]
  exact mono (le_trans (Nat.le_add_left ..) t)

theorem high_limit (hh : h≠0) (sz : 48≤unit h) (b : N≤rounds h L) (lost : x≤N*L) :
    scale h 48 ≤ (↑(high h/power x):ℝ) := by
  have q : upper h 48 ≤ lower h 49 := by
    apply mono
    linarith only [sz]
  exact (weight hh 48).2.trans (by exact_mod_cast q.trans (remaining b lost))

theorem tree_limit (hh : h≠0) (b : N≤rounds h L) (fix : 2*c≤unit h) (i : n≤N)
    (f : ℕ → ℕ) (step : ∀ j<n, f (j+1) ≤ power L*f j)
    (first : f 0≤power c*x) : (f n:ℝ) ≤ scale h 2*x := by
  have le : power (unit h) ≤ lower h 2 := mono (by omega)
  exact (show (f n:ℝ) ≤ (lower h 2:ℝ)*x by
    exact_mod_cast (growth b fix i f step first).trans (Nat.mul_le_mul_right _ le)).trans
    (mul_le_mul_of_nonneg_right (weight hh 2).1 (Nat.cast_nonneg _))

theorem peak_limit (hh : h≠0) (sz : 256≤unit h) (b : N≤rounds h L)
    (fix : 2*c≤unit h) (i : n≤N) (f : ℕ → ℕ) (step : ∀ j<n, f (j+1) ≤ power L*f j)
    (first : f 0≤power c*bundle h) : (f n:ℝ) ≤ scale h 252 :=
  (Nat.cast_le.mpr (inherited sz b fix i f step first)).trans (weight hh 252).1

end AtgCheck.Halving.Scale
