import OAI.NumberTheory.Transcendence.TensorRate.Copy.Cost
import OAI.NumberTheory.Transcendence.TensorRate.Copy.Divisibility

/-! Degeneration to the zero exponent of a tensor with nonnegative
support exponents. On n copies a single equation suffices, priced using
OpenAI's Vandermonde mask. The overhead per copy tends to zero. -/
noncomputable section
namespace AtgCheck.Abelian
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical
open Finset
variable {K E C D J X Y : Type} [Field K]

open Copy Copy.LabelMask Filter Topology
variable [Finite X] {L : Layout E X} {f : X → ℤ} {r : ℕ}

def slice (f : X → ℤ) (T : X → K) (x : X) := if f x = 0 then T x else 0

omit [Finite X] in
lemma pow_exponent (hf : PureExponent L f r) (n : ℕ) :
    PureExponent (L.pow n) (fun x => ∑ i, f (x i)) (n*r) := by
  have coord (i : Fin n) : PureExponent (L.pow n) (fun x => f (x i)) r :=
    ⟨fun K _ z nz => (hf.1 K z nz).pull (Layout.local_eval _ i),fun x => hf.2 (x i)⟩
  simpa only [Fintype.card_fin] using PureExponent.sum coord

def mark (K : Type) [Field K] (e : Prop) : K := if e then 1 else 0

lemma pow_slice (T : X → K) (pos : ∀ x, T x ≠ 0 → 0 ≤ f x) (n : ℕ) :
    (tensorObj L T ^ n * tensorObj (L.pow n)
      (fun x => mark K ((∑ i, f (x i)) = 0))).Res
      (tensorObj L (slice f T) ^ n) := by
  rw [← tensorObj_power, ← tensorObj_power, ← tensorObj_prod]
  refine Copy.res_pull (f := fun x => (x,x)) ?_ ?_
  · exact fun _ _ _ h => ⟨h,h⟩
  intro x
  simp only [tmul,tpow_apply,slice,mark]
  by_cases nz : ∀ i, T (x i) ≠ 0
  · have h : (∑ i, f (x i)) = 0 ↔ ∀ i, f (x i) = 0 := by
      simpa only [mem_univ,forall_const] using sum_eq_zero_iff_of_nonneg
        (s := univ) (f := fun i => f (x i)) (fun i _ => pos _ (nz i))
    simp only [prod_ite_zero,h,mem_univ,forall_const,mul_ite,mul_one,mul_zero]
  push Not at nz
  obtain ⟨i,hi⟩ := nz
  rw [prod_eq_zero (mem_univ i) (by simp [hi]),prod_eq_zero (mem_univ i) hi,zero_mul]

lemma log_degrees (n r : ℕ) (hn : 0 < n) :
    bits (Fin (2*(n*r)+1)) ≤ Real.logb 2 n + Real.logb 2 (2*r+1) := by
  rw [bits,Nat.card_fin,← Real.logb_mul (by positivity) (by positivity)]
  apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
  exact_mod_cast (show 2*(n*r)+1 ≤ n*(2*r+1) by nlinarith)

theorem slice_price [Infinite K] (p : Price K E) (T : X → K)
    (hf : PureExponent L f r) (pos : ∀ x, T x ≠ 0 → 0 ≤ f x) :
    p (tensorObj L (slice f T)) ≤ p (tensorObj L T) := by
  by_cases ne : tensorObj L (slice f T) ≠ 0
  · let s := L.finite_supp.toFinset
    have loc : L.supp ⊆ s := by simp [s]
    let c := Real.logb 2 (2*r+1)
    have lim : Tendsto (fun n : ℕ =>
        p (tensorObj L T) + Copy.wid p s * (Real.logb 2 n / n + c/n))
        atTop (𝓝 (p (tensorObj L T))) := by
      have x : Tendsto (fun n : ℕ => c/(n:ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa only [add_zero,mul_zero] using
        (tendsto_const_nhds (x := p (tensorObj L T))).add
          ((tendsto_const_nhds (x := Copy.wid p s)).mul (Copy.logb_div.add x))
    apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have mask := ((pow_exponent hf n).stamp (K := K)).mono (log_degrees n r hn)
    have bound := mask.cost ((L.supp_pow n).trans loc) p
    have h := ((((fits_self p (tensorObj L T)).pow n).mul bound).res
      (pow_slice (L := L) T pos n)) (pow_ne_zero n ne)
    rw [p.pow] at h
    have pn : (0:ℝ) < n := by positivity
    apply le_of_mul_le_mul_left _ pn
    rw [← add_div, mul_add, ← mul_div_assoc, mul_div_cancel₀ _ pn.ne']
    exact h
  rw [not_ne_iff.mp ne,Price.zero]
  exact p.nonneg _

end AtgCheck.Abelian
