import AtgCheck.ProbeActivation

/-! Different chains pay at different coordinates. A second injection into the roots charges every failed post-test at most once. These are deterministic estimates for a single selected matching. -/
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

variable {J : Type} {A : J → Scope (Item n N k)} {B : Board (Tile n N)}
  {S : Finset (Chain (Tile n N) l)}

/-- The fraction of tiles lost to unmarked leftovers is small enough.
The ceiling errors of the group thresholds are included. -/
def Spare (P : Params) (l : ℕ) (B : Board (Tile n N)) (k : ℕ) :=
  4*k*l*(∑ g, (B.a g:ℝ)) ≤ P.T^2*n*N/(8*k)

def density (P : Params) (k N l : ℕ) := P.T^2*N/(8*k*l)

variable [NeZero k] [NeZero N] [NeZero l]

lemma density_pos : 0 < P.density k N l := by
  have a := P.T_pos
  have m : 0 < (k:ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have d : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have f : 0 < (l:ℝ) := Nat.cast_pos.mpr (NeZero.pos l)
  unfold density
  positivity

omit [NeZero N] in
theorem many (spare : P.Spare l B k) (pack : Packing (B.Good (P.mark s x)) S)
    (high : P.Heavy s x) (h : P.Box x) (unit : s ≤ 1) :
    P.density k N l*n ≤ S.card := by
  have m : 0 < (k:ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have f : 0 < (l:ℝ) := Nat.cast_pos.mpr (NeZero.pos l)
  have e := (Board.count_real pack).trans (add_le_add le_rfl spare)
  have base : P.T^2*n*N/(4*k) ≤ ((marked (P.mark s x)).card:ℝ) := by
    rw [div_le_iff₀ (by positivity),mul_comm ((marked _).card:ℝ)]
    exact high.count h unit
  unfold density
  have t := base.trans e
  field_simp at t ⊢
  linarith

variable [Laws] [Fintype J]

theorem invoice (ready : P.Ready k N l δ) (hs : 0 ≤ s) (unit : s ≤ 1)
    (pack : Packing (B.Good (P.mark s x)) S) (tests : ProbeCover P.M S A) :
    2*P.fee*(S.card - Survey.total A y/δ) ≤ ∑ i, P.charge s y x i := by
  obtain ⟨r,b⟩ := tests
  choose! j u val using
    fun w hw => pays ready hs unit (pack.valid w hw) (b w hw) y
  let f (w : Chain (Tile n N) l) : Item n N k := .inr (w (j w),u w)
  have coordinates : Set.InjOn f S := by
    intro v hv w hw eq
    exact pack.disjoint _ hv _ hw (j v) (j w) (congrArg Prod.fst (Sum.inr.inj eq))
  have roots : Set.InjOn (fun w : Chain (Tile n N) l => r (w 0)) S := by
    intro v hv w hw eq
    exact pack.disjoint _ hv _ hw 0 0 (r.injective eq)
  have loss : (∑ w ∈ S, (A (r (w 0))).test y) ≤ Survey.total A y :=
    sum_inj S _ (fun i => (A i).test y) (fun i => (A i).nn y) roots
  have bill := (sum_le_sum val).trans (sum_inj S f (P.charge s y x) (charge_nn hs) coordinates)
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_div] at bill
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (div_le_div_of_nonneg_right loss ready.pos.le) _) (mul_nonneg (by norm_num) P.fee_pos.le)).trans bill

variable [NeZero n]

theorem reward (ready : P.Ready k N l δ) (hs : 0 ≤ s) (unit : s ≤ 1)
    (pack : Packing (B.Good (P.mark s x)) S) (tests : ProbeCover P.M S A)
    (size : P.density k N l*n ≤ S.card)
    (small : Survey.total A y/n ≤ P.density k N l*δ/4) :
    P.fee*P.density k N l/2 ≤ P.margin s S.card y x := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have loss : Survey.total A y/δ ≤ P.density k N l*n/4 := by
    rw [div_le_iff₀ ready.pos]
    rw [div_le_iff₀ hn] at small
    linarith
  rw [margin,D_split,padding,← sub_div,le_div_iff₀ hn]
  have t : P.density k N l*n/2 ≤ (S.card:ℝ) - 2*(Survey.total A y/δ) := by linarith
  linarith [mul_le_mul_of_nonneg_left t P.fee_pos.le,invoice (y:=y) ready hs unit pack tests]

end Params

end AtgCheck.Probe
