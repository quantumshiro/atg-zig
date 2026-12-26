import AtgCheck.RoundMessages
import AtgCheck.SubstitutionSum

/-! The precision is taken in the complete contraction, including
the signed exterior sum. Telescoping uses the OpenAI Near relation. -/
noncomputable section
namespace AtgCheck.Halving.Scale
open Filter Finset
open scoped Topology
variable {h j b n m u v l k a x y z c r S N C K L : ℕ}
open OAI.NumberTheory.HeckeWeil.Flats

theorem step_count (hh : h≠0) (round : N≤rounds h L) (num : n≤N*C)
    (hc : C≤power (unit h)) (hz : h≤z) : n≤power z := by
  have e : n ≤ h := by
    apply le_trans (num.trans (Nat.mul_le_mul (allowance round) hc))
    rw [product]
    apply le_trans _ (bracket hh).1
    apply mono
    linarith only [Nat.zero_le (unit h)]
  exact e.trans (hz.trans Nat.lt_two_pow_self.le)

theorem telescope (f : ℕ → ℚ) (count : n≤power z)
    (each : ∀ i<n, Near (2*z) (f i) (f (i+1))) :
    Near z (f 0) (f n) := by
  have b : z + Nat.clog 2 (Nat.card (Fin n)) ≤ 2*z := by
    rw [Nat.card_eq_fintype_card,Fintype.card_fin,two_mul]
    exact Nat.add_le_add_left ((Nat.clog_le_iff_le_pow (by decide : 1<2)).2 count) _
  have total := Near.sum (fun i : Fin n => each i i.isLt) b
  rw [Fin.sum_univ_eq_sum_range f,Fin.sum_univ_eq_sum_range (fun i => f (i+1))] at total
  have e : (∑ i ∈ range n, f (i+1)) + f 0 = (∑ i ∈ range n, f i) + f n :=
    (sum_range_succ' f n).symm.trans (sum_range_succ f n)
  have q := total.add_right (f 0-∑ i ∈ range n, f i)
  rw [show (∑ i ∈ range n, f i)+(f 0-∑ i ∈ range n, f i)=f 0 by ring,
    show (∑ i ∈ range n, f (i+1))+(f 0-∑ i ∈ range n, f i)=f n by linarith only [e]] at q
  exact q

open Substitution
theorem contraction (f : ℕ → ℚ) (count : n≤power z)
    (p : ℕ → Substitution.Parameters) (prec : ∀ i<n, (p i).z=2*z)
    (size : ℕ → ℕ) (paths : ∀ i, Fin (size i) → Path (p i))
    (amount : ∀ i, Fin (size i) → ℤ)
    (input : ∀ i<n, f i=contract (paths i) (amount i) Path.exactValue)
    (output : ∀ i<n, f (i+1)=contract (paths i) (amount i) Path.kept)
    (budget : ∀ i<n, (∑ j, |(amount i j:ℝ)|) ≤ (2:ℝ)^((p i).b*(p i).U)) :
    Near z (f 0) (f n) := by
  refine telescope f count (fun i hi => ?_)
  rw [input i hi,output i hi,← prec i hi]
  exact substitution _ _ (budget i hi)

end AtgCheck.Halving.Scale
