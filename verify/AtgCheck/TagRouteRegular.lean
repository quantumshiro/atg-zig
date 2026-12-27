import AtgCheck.TagRouteVariation

/-! A single structural bound for the number, radii, curvatures and gradient sizes of the scalar problems. It is independent of height and precision. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Box
open AtgCheck.Probe.Family
variable [Fintype I] {q : I → Atom} {x y z u v : I → ℝ} {H : ℝ}

structure Regular (q : I → Atom) (n : ℕ) (H : ℝ) : Prop where
  one : 1 ≤ H
  size : (Fintype.card I : ℝ) ≤ n*H
  radius : ∀ i, top q i ≤ H
  smooth : ∀ i, 2*((q i).c+(q i).b) ≤ H
  strong : ∀ i, 1/H ≤ (q i).c

namespace Regular
variable (r : Regular q n H)
include r

lemma positive : 0 < H := lt_of_lt_of_le zero_lt_one r.one

lemma abs (hx : Family.Box q x) (i : I) : |x i| ≤ H :=
  (abs_of_nonneg (hx i).1).le.trans ((hx i).2.trans (r.radius i))

lemma sub (hx : Family.Box q x) (hy : Family.Box q y) (i : I) : |x i-y i| ≤ H :=
  abs_le.mpr ⟨by linarith [(hx i).1,(hy i).2,r.radius i],
    by linarith [(hy i).1,(hx i).2,r.radius i]⟩

lemma total (ha : 0 ≤ a) (b : ∀ i, x i ≤ a) :
    totalN n x ≤ H*a := by
  by_cases hn : n = 0
  · simpa [totalN,hn] using mul_nonneg r.positive.le ha
  rw [totalN,div_le_iff₀ (by positivity)]
  refine le_trans ?_ (show (Fintype.card I : ℝ)*a ≤ H*a*n from ?_)
  · simpa using sum_le_card_nsmul univ x a (fun i _ => b i)
  linarith only [mul_le_mul_of_nonneg_right r.size ha]

lemma total_abs (ha : 0 ≤ a) (b : ∀ i, |x i| ≤ a) : |totalN n x| ≤ H*a := by
  refine le_trans (show |totalN n x| ≤ totalN n (fun i => |x i|) from ?_) (r.total ha b)
  rw [totalN,totalN,abs_div,abs_of_nonneg (show (0:ℝ) ≤ n from Nat.cast_nonneg n)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)

lemma norm (ha : 0 ≤ a) (b : ∀ i, |x i| ≤ a) :
    normN n x ≤ H*a := by
  apply le_of_sq_le_sq _ (mul_nonneg r.positive.le ha)
  rw [norm_sq,inner_sq,mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_right (show H ≤ H^2 by nlinarith [r.one]) (sq_nonneg a))
  exact r.total (sq_nonneg a) (fun i => (sq_abs _).symm.le.trans
    (pow_le_pow_left₀ (abs_nonneg _) (b i) _))

lemma grad (hx : Family.Box q x) (i : I) :
    |Family.grad q x i| ≤ H^2 := by
  have h := (q i).smooth 0 (x i)
  rw [(q i).grad_zero,sub_zero,sub_zero] at h
  exact h.trans ((mul_le_mul (r.smooth _) (r.abs hx i) (abs_nonneg _) r.positive.le).trans_eq
    (sq H).symm)

lemma cap_grad (hs : s ≤ 1) (i : I) : s*(q i).grad (q i).cap ≤ H^2 := by
  have nn : 0 ≤ (q i).grad (q i).cap :=
    (q i).grad_zero.symm.le.trans ((q i).grad_mono (q i).length)
  exact (mul_le_of_le_one_left nn hs).trans ((le_abs_self _).trans
    (r.grad (x:=top q) (fun j => ⟨(q j).length,le_rfl⟩) i))

lemma grad_norm (hx : Family.Box q x) :
    normN n (Family.grad q x) ≤ H^3 := by
  rw [show H^3=H*H^2 by ring]
  exact r.norm (sq_nonneg H) (r.grad hx)

lemma norm_arg (hs : 0 < s) (hz : 0 ≤ z) :
    normN n (arg q s z) ≤ H^2 := by
  rw [sq]
  exact r.norm r.positive.le (r.abs (feasible q hs hz))

end Regular

end Box

end AtgCheck.TagRoute
