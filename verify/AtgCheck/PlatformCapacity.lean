import AtgCheck.PlatformCompile

/-! The identity branch also occupies ROM. Every rail has two
ports and its two letters require at least one bit. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset StageDescent.Series
open scoped Classical
open AtgCheck.Probe AtgCheck.Probe.Dyadic Subdivision
open AtgCheck.TagRoute.Hardware

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {b : Budget} {D : ℕ → ℕ} {n j z : ℕ} {r : Series.Rate} {c : Config r}

namespace Platform
variable (a : Platform F b D n)

theorem identity_size (rails : Link.Identity.Rails a.frame a.board.pins (T n)) :
    2*b.E n ≤ ∑ i, (rails.schedule i).length := by
  rw [rails.size,a.count]
  have two (j : a.frame.J) : 2 ≤ Fintype.card (a.frame.P j) * rails.bits j := by
    obtain ⟨ha,hp,_⟩ := a.axes.1 j
    rw [Nat.card_eq_fintype_card] at ha hp
    have slots := Fintype.card_le_of_injective _ (rails.letter j).injective
    rw [ha,words] at slots
    rw [hp]
    have : 0 < rails.bits j := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h] at slots
      exact (by decide : ¬ 2 ≤ 2^0) slots
    omega
  simpa [mul_comm] using sum_le_sum (s:=univ) (fun j _ => two j)

theorem target_capacity (ok : a.Targets c j z) {i} (fit : a.Fits c j z (some i)) :
    824*b.E n + T n*12 ≤ T n*a.board.commands ∧
    824*b.E n + T n*11 ≤ T n*a.board.steps := by
  obtain ⟨t⟩ := ok i fit
  have count := a.identity_size t.placement.rails
  have rom := sum_le_sum (s:=univ) (fun i _ => (t.placement.identity i).1)
  have clk := sum_le_sum (s:=univ) (fun i _ => (t.placement.identity i).2)
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul] at rom clk
  constructor <;> omega

/-- If B is also used as an upper bound on the entire ROM, the
current unrolled dictionary compiler cannot serve any fitting graph. -/
theorem exceeds_auxiliary (align : b.Aligned n) (ok : a.Targets c j z)
    {i} (fit : a.Fits c j z (some i)) : b.B n < T n*a.board.commands := by
  have cap := (a.target_capacity ok fit).1
  have le : b.B n ≤ e b.A n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by decide) (Nat.sub_le_sub_left (Nat.mul_le_mul_left n (Nat.le_add_right _ _)) _))
  have := b.Epos n
  have := align.lower
  omega

variable {k W l : ℕ} [NeZero k] [NeZero l] {P : Params} {K : Kit P k W l}
  {C : ClockFor K} {L H m : ℕ} {g : Geometry}
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem demand (margin : r.ε < c.A) (align : c.A = b.A) (z : ℕ) (g : Geometry)
    (routing : ∀ᶠ n in atTop, Covers C r.κ L H m n) :
    ∃ j : ℕ, (c.A:ℝ) < j*r.drop ∧ ∀ᶠ n in atTop, ∀ {D : ℕ → ℕ} (a : Platform F b D n),
      a.Sources c g j C L H m → a.Targets c j z → b.B n < T n*a.board.commands := by
  obtain ⟨j,_,le,h⟩ := compile (F:=F) c b g margin align z routing
  refine ⟨j,le,?_⟩
  filter_upwards [h,b.eventual] with n good ok D a src tgt
  obtain ⟨i,fit⟩ := (good a src tgt).2.2.1
  exact a.exceeds_auxiliary ok tgt fit

end Platform
end AtgCheck.Feedback.Bridge
