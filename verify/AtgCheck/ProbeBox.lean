import AtgCheck.ProbeCost

/-! Uniform bounds on the whole box and both branches of the clipping threshold. Positive excess of f forces a positive density of eligible tiles. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

variable {n N l : ℕ}
namespace Params
variable {P : Params} {x y : Distances n N k}

def base (P : Params) (k N : ℕ) := (N:ℝ)^2 + 2*k*N*(P.M+1)^2

lemma top [NeZero n] : innerN n (Family.top P.atom : Distances n N k)
    (Family.top P.atom) = P.base k N := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  simp [base,innerN,Family.top,atom,Tile,Axis]
  field_simp

lemma Box.inner [NeZero n] (h : P.Box x) : innerN n x x ≤ P.base k N := by
  rw [← top (n:=n),innerN,innerN]
  refine div_le_div_of_nonneg_right (sum_le_sum (fun i _ => ?_)) (by positivity)
  exact mul_self_le_mul_self (h i).1 (h i).2

lemma Box.tile_le (h : P.Box x) (i : Tile n N) : ∑ u, P.v x i u^2 ≤ 2*(k:ℝ) := by
  have v := sum_le_card_nsmul (univ : Finset (Axis k)) (fun u => P.v x i u^2) 1 (by
    intro u _
    simpa using pow_le_pow_left₀ (P.v_nn x _ u) (h.v_le i u) 2)
  simpa [Axis] using v

lemma Box.sum_le (h : P.Box x) : P.sum_sq x ≤ n*N*(2*(k:ℝ)) := by
  simpa [Tile,nsmul_eq_mul,sum_sq] using
    sum_le_card_nsmul univ (fun i => ∑ u, P.v x i u^2) _ (fun i _ => h.tile_le i)

structure Control (P : Params) (k N : ℕ) : Prop where
  small : P.c * P.base k N ≤ P.α
  tiny : P.α * (P.T^4 + 2*k*P.T^2) ≤ P.β
  cutoff : 2*P.α ≤ P.β

def Heavy (P : Params) (s : ℝ) (x : Distances n N k) :=
  n*N*P.T^2 ≤ s * P.sum_sq x

variable [NeZero n] [NeZero N]

omit [NeZero N] in
lemma Box.cost_le (h : P.Box x) (g : P.Control k N) :
    P.f x ≤ P.α + P.B N*P.sum_sq x/n := by
  rw [f_eq]
  exact add_le_add ((mul_le_mul_of_nonneg_left h.inner P.strong.le).trans g.small) le_rfl

lemma Box.small_scale (h : P.Box x) (g : P.Control k N) (pos : 0 < s) (small : s ≤ P.T^4) :
    P.f x ≤ P.j s := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have t := P.T_pos
  rw [j,min_eq_right (one_div_le_one_div_of_le pos small)]
  refine (h.cost_le g).trans ((add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.sum_le (P.B_nn N)) hn.le)).trans ?_)
  rw [B]
  field_simp
  linarith [g.tiny]

lemma Box.heavy_of_cost (h : P.Box x) (g : P.Control k N)
    (pos : 0 < s) (unit : s ≤ 1) (high : P.j s < P.f x) : P.Heavy s x := by
  have hs : P.T^4 < s := lt_of_not_ge (fun e => high.not_ge (h.small_scale g pos e))
  rw [j,min_eq_left (one_div_le_one_div_of_le (pow_pos P.T_pos 4) hs.le)] at high
  have hi : P.β < s*P.f x := by
    rwa [mul_one_div,div_lt_iff₀ pos,mul_comm] at high
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have t := P.T_pos
  by_contra! bad
  unfold Heavy at bad
  push Not at bad
  have e : s * (P.B N * P.sum_sq x/n) ≤ P.α := by
    unfold B
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left bad.le P.α_pos.le]
  linarith [mul_le_mul_of_nonneg_left (h.cost_le g) pos.le,
    mul_le_of_le_one_left P.α_pos.le unit,g.cutoff]

end Params

end AtgCheck.Probe
