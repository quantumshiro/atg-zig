import AtgCheck.StageDescentMachine

noncomputable section
namespace AtgCheck.StageDescent
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Finset Filter
open scoped Classical Topology

open AtgCheck.Transfer.Growth
namespace Series

/-! Section 14 assembled with the input constructions of §§10–13
as explicit hypotheses. All large-scale bounds hold at a threshold
independent of the program and the assignments of the nonrail pins. -/

def switches (A z n : ℕ) := z * e A n * (Binary.bits (n^4)).length

theorem switch_size (r : Rate) (A z : ℕ) :
    ∀ᶠ n in atTop, r.target A n + switches A z n ≤ (e A n:ℝ)*hp r.ε n := by
  have p : Slow N (fun n => (z:ℝ) * (2 * (n:ℝ)^4)) :=
    Slow.poly ((Poly.const N _).mul ((Poly.const N _).mul (Poly.power N 4)))
  filter_upwards [p.bound r.half,(hp_top r.half).eventually (eventually_ge_atTop 2)] with n hn h2
  have d : ((Binary.bits (n^4)).length:ℝ) ≤ 2 * (n:ℝ)^4 := by
    exact_mod_cast (Binary.depth _).le.trans (Nat.sub_le ..)
  have l := (mul_le_mul_of_nonneg_left d (Nat.cast_nonneg z)).trans hn
  change _ ≤ hp (r.ε/2) n at l
  have q : hp r.ε n = hp (r.ε/2) n * hp (r.ε/2) n := by rw [←hp_add,add_halves]
  have h := Nat.cast_nonneg (α:=ℝ) (e A n)
  rw [q,Rate.target,switches,Nat.cast_mul,Nat.cast_mul]
  apply le_trans _ (show (e A n:ℝ)*(2*hp (r.ε/2) n) ≤ _ from
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (hp_pos.le)) h)
  nlinarith only [mul_le_mul_of_nonneg_left l h]

namespace Config

variable {S I X F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Finite X]
variable {r : Rate} (c : Config r)

/-- Theorem 9.1 after specifying the per-height construction. No
next-dimensional flat, accelerated spectral bound, or global precision
guarantee is used among the inputs. The switch allowance z is any fixed
number of gates per pin and per layer. -/
theorem accelerate (K z : ℕ) (g : Geometry) (width : ℝ) :
    ∃ j u : ℕ, (c.A:ℝ) < j*r.drop ∧
      ∀ᶠ n in atTop, ∃ h : c.Valid n, ∀ (E : ℕ) (rails : Rails c.A n E)
        (s : Program S I X) (L : Layout F X),
        Laws (Frame.cost L) width → c.Builds s L g h rails j →
        ∀ x, s.size x ≤ T n * V n → s.bits x = 0 →
        ∃ y, (s.size y:ℝ)+switches c.A z n ≤ (e c.A n:ℝ)*hp r.ε n ∧
          s.bits y ≤ j*c.L*(n+1)^2 ∧
          (∃ t : ℕ, 2^s.bits y * H K n * t = T n ∧ 0 < t) ∧
          ∀ i, Saved (Frame.cost L) E (e c.A n*H u n) (g.delta/2)
            (s.value x i) (s.value y i) := by
  obtain ⟨j,hj⟩ := r.rounds c.A
  obtain ⟨u,hu⟩ := c.descent (S:=S) (I:=I) (X:=X) (F:=F)
  refine ⟨j,u,hj,?_⟩
  filter_upwards [c.ready,hu,e_eq c.A,r.thresholds,switch_size r c.A z,replicas (j*c.L) K,
    negligible ((Slow.const J width).mul (c.slow j)) c.A (half_pos g.positive),
    negligible (Slow.const J j) c.A (by norm_num : (0:ℝ)<800)] with n h step he th sz rep gap len
  refine ⟨h,fun E rails s L law build x hx bx => ?_⟩
  have start : (s.size x:ℝ) ≤ Rate.startCap c.A n := by
    rw [Rate.startCap,hp_nat]
    exact_mod_cast hx.trans_eq he.symm
  have jsmall : j ≤ 800*E := by exact_mod_cast len E rails.lower
  obtain ⟨y,Y,B,t⟩ := (step h E rails j s L g width law build).stop th.1 th.2
    jsmall hj.le x start bx
  have bits : s.bits y ≤ j*c.L*(n+1)^2 := by
    rw [mul_assoc]
    exact B
  refine ⟨y,(add_le_add_left Y _).trans sz,bits,rep _ bits,fun i => ?_⟩
  obtain ⟨d⟩ := t i
  exact d.save law (gap E rails.lower)

end Config
end Series
end AtgCheck.StageDescent
