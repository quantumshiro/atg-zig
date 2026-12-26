import AtgCheck.AdvanceWalk

/-! Telescoping the minimum mean squared error of predicting the
endpoint of a lazy walk, conditional on its start. -/
noncomputable section
namespace AtgCheck.Poincare
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Finset
open scoped BigOperators Classical
local instance : Laws := Laws.hwAssembled

open OAI.NumberTheory.Transcendence Schanuel CAT
variable {X A Y : Type} [Fintype X] [Fintype A]

variable [Nonempty A] [MetricSpace Y] [Space Y] [CompleteSpace Y]
  (w : Walk X A) (f : X → Y)

def forecast (n : ℕ) (x : X) := center (fun a => f (along w n a x))

def noise (n : ℕ) := journey w n f (forecast w f n)

theorem predict (n : ℕ) (g : X → Y) :
    noise w f n + (𝔼 x, dist (forecast w f n x) (g x)^2) ≤ journey w n f g := by
  unfold noise journey
  rw [← expect_add_distrib]
  exact expect_le_expect fun x _ => variance (fun a => f (along w n a x)) (g x)

theorem minimum (n : ℕ) (g : X → Y) : noise w f n ≤ journey w n f g :=
  (le_add_of_nonneg_right (expect_nonneg (fun _ _ => sq_nonneg _))).trans (predict w f n g)

theorem next (n : ℕ) :
    noise w f n + chargeWalk w (forecast w f n) (forecast w f (n+1)) ≤ noise w f (n+1) := by
  let u := forecast w f (n+1)
  let v x := 𝔼 a, dist (f (along w n a x)) (forecast w f n x)^2
  have advance (x : X) (b : A) :
      v (w.edge b x)+dist (forecast w f n (w.edge b x)) (u x)^2 ≤
        𝔼 a, dist (f (along w n a (w.edge b x))) (u x)^2 :=
    variance (fun a => f (along w n a (w.edge b x))) (u x)
  change (𝔼 x, v x) + (𝔼 x, 𝔼 b, dist (forecast w f n (w.edge b x)) (u x)^2) ≤
    𝔼 x, 𝔼 a, dist (f (along w (n+1) a x)) (u x)^2
  rw [← stationary_one w v,← expect_add_distrib]
  apply expect_le_expect
  intro x _
  rw [first_step w n x (fun z => dist (f z) (u x)^2),← expect_add_distrib]
  exact expect_le_expect fun b _ => advance x b

theorem growing (n : ℕ) : noise w f n ≤ noise w f (n+1) :=
  (le_add_of_nonneg_right (show 0 ≤ chargeWalk w (forecast w f n) (forecast w f (n+1))
    from expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _)).trans (next w f n)

omit [Nonempty A] [Space Y] [CompleteSpace Y] in
theorem placed {c : ℝ} (h : Bound w c) (r : Price ℚ Y) (hr : r.d=dist) :
    scatter f ≤ c*chargeWalk w f f := by
  have a := h (r.pull f)
  unfold chargeWalk
  rw [expect_comm (f:=fun x b => dist (f (w.edge b x)) (f x)^2)]
  simpa only [scatter,spread,cost,move,hop,Price.d_pull,hr,
    dist_comm (f _) (f _)] using a

variable [Nonempty X] {c : ℝ}

theorem amortized (r : Price ℚ Y) (hr : r.d=dist) (h : Bound w c) (hc : 0 ≤ c)
    (n : ℕ) : n * scatter f ≤ (6*n+12*c)*noise (stay w) f n := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    exact mul_nonneg (by positivity)
      (expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _)
  | succ n ih =>
    let u := forecast (stay w) f n
    let v := forecast (stay w) f (n+1)
    have base := trip (stay w) n f u
    have a := placed w u h r hr
    have b := mul_le_mul_of_nonneg_left (half w u v) hc
    have d := mul_le_mul_of_nonneg_left (next (stay w) f n) hc
    have e := mul_le_mul_of_nonneg_left (growing (stay w) f n) (show 0 ≤ (n:ℝ)+1 by positivity)
    change scatter f ≤ 3*(2*noise (stay w) f n + scatter u) at base
    change c*(noise (stay w) f n + chargeWalk (stay w) u v) ≤ _ at d
    rw [Nat.cast_succ]
    linear_combination ih + base + 3*a + 3*b + 12*d + 6*e

theorem long_walk (r : Price ℚ Y) (hr : r.d=dist) (h : Bound w c) (hc : 0 ≤ c)
    {n : ℕ} (hn : 0<n) :
    scatter f ≤ (6+12*c/n)*journey (stay w) n f f := by
  have pos : (0:ℝ)<n := by positivity
  apply le_of_mul_le_mul_left _ pos
  apply (amortized w f r hr h hc n).trans
  apply (mul_le_mul_of_nonneg_left (minimum (stay w) f n f) (by positivity)).trans
  exact le_of_eq (by field_simp)

end AtgCheck.Poincare
