import AtgCheck.ProbeData

/-! A successful probe forces one of its signed readings to drop by half. Its contribution to (s/2)D_f pays at least twice the installation charge. -/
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

structure Budget (P : Params) (k N l : ℕ) : Prop where
  control : P.Control k N
  short : P.gait k N ≤ 1/2
  step : 0 < P.threshold k - P.tol k
  long : 1+P.tol k < (l:ℝ)*(P.threshold k-P.tol k)
  fee : 2*P.fee ≤ P.α/(32*k*N)
  core : (1+2*k)*N*P.fee ≤ 1

structure Ready (P : Params) (k N l : ℕ) (δ : ℝ) : Prop extends P.Budget k N l where
  pos : 0 < δ
  pre : Accurate k N P.M (P.tol k) δ
  post : Accurate k l P.M (P.tol k) δ

def charge (P : Params) (s : ℝ) (y x : Distances n N k) (i : Item n N k) :=
  s/2 * (P.atom i).rem (y i) (x i)

lemma charge_nn (hs : 0 ≤ s) (i : Item n N k) :
    0 ≤ P.charge s y x i := mul_nonneg (div_nonneg hs (by norm_num)) (Atom.rem_nn ..)

lemma D_split (s : ℝ) (x y : Distances n N k) :
    s/2*P.D y x = (∑ i, P.charge s y x i)/n := by
  rw [D,Family.exact_divergence,totalN,← mul_div_assoc,mul_sum]
  rfl

variable [NeZero k]

lemma forced [Laws] {A : Scope (Item n N k)} {w : Chain (Tile n N) l}
    {B : Board (Tile n N)} (r : P.Ready k N l δ) (unit : s ≤ 1)
    (good : B.Good (P.mark s x) w) (test : ProbeTest A P.M w) (small : A.test y ≤ δ) :
    ∃ i u, P.Eligible s x (w i) u ∧ P.v y (w i) u ≤ P.v x (w i) u / 2 := by
  obtain ⟨u,hm⟩ := good.2.2
  obtain ⟨i,d⟩ := test.short r.post small u r.step r.long
  have a := P.mark_some s x (w i) u (hm i)
  refine ⟨i,u,a,d.trans ?_⟩
  linarith [a.large unit]

variable [NeZero N]

theorem gain {j : Tile n N} {u : Axis k} (hs : 0 ≤ s) (h : P.Eligible s x j u)
    (decrease : P.v y j u ≤ P.v x j u/2) :
    P.α/(32*k*N) ≤ P.charge s y x (.inr (j,u)) := by
  have m : 0 < (k:ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have d : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have t := P.T_pos
  have sq : (P.v x j u/2)^2 ≤ (P.v y j u-P.v x j u)^2 := by
    nlinarith [P.v_nn x j u,P.v_nn y j u]
  have e : P.B N * (P.v y j u-P.v x j u)^2 ≤
      (P.atom (.inr (j,u))).rem (y (.inr (j,u))) (x (.inr (j,u))) :=
    (P.atom (n:=n) (N:=N) (k:=k) (.inr (j,u))).convex_change _ _
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left sq (P.B_nn N)).trans e) (div_nonneg hs (by norm_num)))
  rw [B]
  unfold Eligible at h
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h P.α_pos.le]

variable [Laws] [NeZero l]

lemma pays {A : Scope (Item n N k)} {w : Chain (Tile n N) l}
    {B : Board (Tile n N)} (r : P.Ready k N l δ) (hs : 0 ≤ s) (unit : s ≤ 1)
    (good : B.Good (P.mark s x) w) (test : ProbeTest A P.M w) (y : Distances n N k) :
    ∃ i u, 2*P.fee*(1-A.test y/δ) ≤ P.charge s y x (.inr (w i,u)) := by
  by_cases small : A.test y ≤ δ
  · obtain ⟨i,u,h,g⟩ := forced r unit good test small
    exact ⟨i,u,(mul_le_of_le_one_right (mul_nonneg (by norm_num) P.fee_pos.le)
      (sub_le_self _ (div_nonneg (A.nn y) r.pos.le))).trans (r.fee.trans (gain hs h g))⟩
  have t : 1 ≤ A.test y/δ := (one_le_div r.pos).mpr (le_of_not_ge small)
  exact ⟨0,(false,0),(mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) P.fee_pos.le)
    (sub_nonpos.mpr t)).trans (charge_nn hs _)⟩

end Params

end AtgCheck.Probe
