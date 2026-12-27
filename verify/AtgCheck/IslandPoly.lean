import AtgCheck.IslandDevice

/-! The remaining multiplicative factor is a polynomial in log h,
uniform in the size of the entering stage. -/
noncomputable section
namespace AtgCheck.Islands
open Finset
open scoped Classical

open Filter Transfer.Growth StageDescent.Series

def coefficient (B c C n K : ℕ) : ℝ :=
  6+10000*(2*B*((2+4*(C:ℝ))*factor c n K)+1)*c^9*(1+(n+c:ℝ))

theorem polynomial {K : ℕ → ℕ} (p : Poly N (fun n => K n)) (B c C : ℕ) :
    Poly N (fun n => coefficient B c C n (K n)) := by
  have pc := Poly.const N (c:ℝ)
  have t := Poly.scale N
  have a := pc.mul t
  have layers := (Poly.const N 6).add ((Poly.const N 2).mul (a.pow 2))
  have body := (Poly.const N 1).add (((Poly.const N 800).mul p).mul a)
  have f := (Poly.const N 13).add (body.mul layers)
  have r := (Poly.const N (2*(B:ℝ))).mul ((Poly.const N (2+4*(C:ℝ))).mul f)
  have w := (Poly.const N 10000).mul (r.add (Poly.const N 1))
  have m := (Poly.const N 1).add (t.add pc)
  simp only [coefficient,factor,layerFactor,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,Nat.cast_pow]
  exact (Poly.const N 6).add ((w.mul (pc.pow 9)).mul m)

lemma tag_width {κ : ℝ} (hk : 0≤κ) {g n : ℕ} (le : g ≤ h n) :
    (StageDescent.Series.width κ g:ℝ) ≤ 2*h n*hp κ n := by
  have one : 1 ≤ (h n:ℝ) := by exact_mod_cast (hpos (n:=n))
  have e : 1 ≤ (h n:ℝ)*hp κ n := one_le_mul_of_one_le_of_one_le one (hp_unit hk)
  have u := Real.rpow_le_rpow (Nat.cast_nonneg (α:=ℝ) g)
    (Nat.cast_le.mpr le) (show 0≤1+κ by positivity)
  rw [Real.rpow_add (zero_lt_one.trans_le one),Real.rpow_one,← hp_real κ n] at u
  unfold StageDescent.Series.width
  have v := Nat.ceil_lt_add_one (Real.rpow_nonneg (by positivity : 0≤(g:ℝ)) (1+κ))
  linarith only [e,u,v]

end AtgCheck.Islands
