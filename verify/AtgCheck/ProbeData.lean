import AtgCheck.ProbeCoverage

/-! Endpoint distances summed over data paths. Distinct starting roots let the total discrepancy pay directly for bad paths. Each tile occurs on exactly one path. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

variable {n N l : ℕ} {J : Type} {P : Params}
  {x y : Distances n N k} {A : J → Scope (Item n N k)}

def DataCover (M : ℝ) (A : J → Scope (Item n N k)) :=
  ∃ r : Fin n ↪ J, ∀ i, DataTest (A (r i)) M i

def ProbeCover [NeZero l] (M : ℝ) (S : Finset (Chain (Tile n N) l))
    (A : J → Scope (Item n N k)) :=
  ∃ r : Tile n N ↪ J, ∀ w ∈ S, ProbeTest (A (r (w 0))) M w

lemma sum_inj [Fintype J] (I : Finset X) (g : X → J) (f : J → ℝ)
    (nf : ∀ i, 0 ≤ f i) (inj : Set.InjOn g I) :
    ∑ i ∈ I, f (g i) ≤ ∑ i, f i := by
  rw [← sum_image inj]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nf i)

namespace Params

def segments (P : Params) (x : Distances n N k) (i : Fin n) :=
  lengths P.M (scores x (fun j => (i,j)))

lemma cauchy (h : P.sum_sq x ≤ n*N*P.T^2) :
    ∑ i, P.segments x i ≤ n*N*P.T := by
  let v (j : Tile n N) := ∑ u, P.v x j u^2
  have a (j : Tile n N) : 2*P.T*√(v j) ≤ v j+P.T^2 := by
    have nn : 0 ≤ v j := sum_nonneg (fun _ _ => sq_nonneg _)
    nlinarith [Real.sq_sqrt nn,sq_nonneg (P.T-√(v j))]
  have e : (∑ j, √(v j)) = ∑ i, P.segments x i := Fintype.sum_prod_type _
  rw [← e]
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ)<2) P.T_pos)
  rw [mul_sum]
  refine (sum_le_sum (s:=univ) (fun i _ => a i)).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  change P.sum_sq x + (Fintype.card (Fin n × Fin N):ℝ) * P.T^2 ≤ _
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul]
  linarith

def gait (P : Params) (k N : ℕ) :=
  P.tol k + N*(P.T+√(2*(k:ℝ))*P.tol k)

variable [Laws] [NeZero k]

lemma data_cost {i : Fin n} {B : Scope (Item n N k)}
    (h : P.Box x) (test : DataTest B P.M i) (r : Accurate k N P.M (P.tol k) δ)
    (pos : 0 < δ) :
    data x i ≤ (P.tol k + N*(√(2*(k:ℝ))*P.tol k)) + P.segments x i + N/δ * B.test x := by
  have e := P.tol_pos k
  by_cases b : B.test x ≤ δ
  · apply (test.short r e.le b).trans
    have nonneg := mul_nonneg (div_nonneg (Nat.cast_nonneg N) pos.le) (B.nn x)
    unfold segments
    linarith
  · apply (h.data i).2.trans
    have t : (N:ℝ) ≤ N/δ*B.test x := by
      rw [div_mul_eq_mul_div,le_div_iff₀ pos]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge b) (Nat.cast_nonneg N)
    have v : 0 ≤ P.segments x i := lengths_nonneg
    exact t.trans (le_add_of_nonneg_left (by positivity))

variable [Fintype J] [NeZero n] [NeZero N]

omit [NeZero N] in
lemma mean_le (h : P.Box x) (cover : DataCover P.M A)
    (r : Accurate k N P.M (P.tol k) δ) (pos : 0 < δ)
    (low : P.sum_sq x ≤ n*N*P.T^2) :
    mean x ≤ P.gait k N + (N:ℝ)/δ * (Survey.total A x/n) := by
  obtain ⟨root,t⟩ := cover
  have cost := sum_le_sum (s:=univ) fun i _ => data_cost h (t i) r pos
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_sum] at cost
  have control : (∑ i, (A (root i)).test x) ≤ Survey.total A x :=
    sum_inj univ root (fun j => (A j).test x) (fun j => (A j).nn x) root.injective.injOn
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [mean,totalN,div_le_iff₀ hn,gait,add_mul,mul_assoc (N/δ : ℝ),div_mul_cancel₀ _ hn.ne']
  linarith [cauchy low,mul_le_mul_of_nonneg_left control (div_nonneg (Nat.cast_nonneg N) pos.le)]

theorem heavy (h : P.Box x) (cover : DataCover P.M A) (control : P.Control k N)
    (short : P.gait k N ≤ 1/2) (r : Accurate k N P.M (P.tol k) δ) (pos : 0 < δ)
    (small : Survey.total A x/n ≤ δ/(2*N)) (hs : 0 < s) (unit : s ≤ 1)
    (ex : 0 < P.excess s x) : P.Heavy s x := by
  by_cases high : P.j s < P.f x
  · exact h.heavy_of_cost control hs unit high
  have g := not_lt.mp high
  unfold excess at ex
  split at ex
  next e =>
    subst s
    by_contra! bad
    unfold Heavy at bad
    push Not at bad
    rw [one_mul] at bad
    have v := mean_le h cover r pos bad.le
    have m : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    have t := mul_le_mul_of_nonneg_left small (div_nonneg m.le pos.le)
    rw [show (N:ℝ)/δ*(δ/(2*N)) = 1/2 by field_simp] at t
    exact ex.not_ge (max_le (by linarith) (by linarith))
  · linarith
end Params

end AtgCheck.Probe
