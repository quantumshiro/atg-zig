import AtgCheck.Feedback

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology


namespace Bridge
open StageDescent.Series

/-! Uniform form of the descent theorem. The frame, pin and
program types may depend on the scale. Constants are chosen
before any of those types, including their cardinalities. -/
open AtgCheck.Transfer.Growth

variable {r : Series.Rate} (c : Config r)

structure Threshold (g : Geometry) (W : ℝ) (K z j u n : ℕ) : Prop where
  ready : c.Valid n
  accelerate : ∀ {S I X F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Finite X]
    (E : ℕ) (rails : Rails c.A n E) (s : Program S I X) (L : Layout F X) (w : ℝ),
    w ≤ W → StageDescent.Laws (Frame.cost L) w → c.Builds s L g ready rails j →
    ∀ x, s.size x ≤ T n * V n → s.bits x = 0 →
      ∃ y, (s.size y:ℝ)+switches c.A z n ≤ (e c.A n:ℝ)*hp r.ε n ∧
        s.bits y ≤ j*c.L*(n+1)^2 ∧
        (∃ t : ℕ, 2^s.bits y * H K n * t = T n ∧ 0 < t) ∧
        ∀ i, Saved (Frame.cost L) E (e c.A n*H u n) (g.delta/2)
          (s.value x i) (s.value y i)

theorem uniform (g : Geometry) (W : ℝ) (K z : ℕ) :
    ∃ j u : ℕ, (c.A:ℝ) < j*r.drop ∧
      ∀ᶠ n in atTop, Threshold c g W K z j u n := by
  obtain ⟨j,hj⟩ := r.rounds c.A
  obtain ⟨u,hu⟩ := c.denom
  refine ⟨j,u,hj,?_⟩
  filter_upwards [c.ready,hu,e_lower c.A,Series.size c.cost r.pos c.growth c.A c.b r.a,
    e_eq c.A,r.thresholds,switch_size r c.A z,replicas (j*c.L) K,
    negligible ((Slow.const J W).mul (c.slow j)) c.A (half_pos g.positive),
    negligible (Slow.const J j) c.A (by norm_num : (0:ℝ)<800)]
    with n h bit small cost he th sz rep gap len
  refine ⟨h,?_⟩
  intro S I X F _ _ _ E rails s L width le law build x hx bx
  have step : s.Step r (c.limits u n E) c.A n j (Frame.cost L) ((2-g.delta)*E) := by
    intro v hv bv high
    obtain ⟨y,hy,by',steps⟩ := build v hv bv (r.target_low.trans high.le)
    refine ⟨y,hy.trans (cost h _ (Nat.cast_nonneg _) _ le_rfl),by',fun i => ?_⟩
    obtain ⟨s'⟩ := steps i
    exact ⟨(s'.descent law (h.losses (small.trans rails.lower))).weaken
      le_rfl le_rfl (bit h E rails _ (Nat.cast_nonneg _) hv)
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left h.count _))⟩
  have start : (s.size x:ℝ) ≤ Series.Rate.startCap c.A n := by
    rw [Series.Rate.startCap,hp_nat]
    exact_mod_cast hx.trans_eq he.symm
  have jsmall : j ≤ 800*E := by exact_mod_cast len E rails.lower
  obtain ⟨y,Y,B,t⟩ := step.stop th.1 th.2 jsmall hj.le x start bx
  have bits : s.bits y ≤ j*c.L*(n+1)^2 := by rw [mul_assoc];exact B
  refine ⟨y,(add_le_add_left Y _).trans sz,bits,rep _ bits,fun i => ?_⟩
  obtain ⟨d⟩ := t i
  exact d.save law ((mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)).trans (gap E rails.lower))

end Bridge
end AtgCheck.Feedback
