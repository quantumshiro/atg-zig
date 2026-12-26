import AtgCheck.AppStageCost

/-! Proposition B.6. Telescope actual increments along reverse
inclusion. Every optimal basis gives the same pointwise sum,
including when some scores coincide. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable {A B C D : Family K R E} {s t : Finset (Pos E)}

open scoped RealInnerProductSpace
open MeasureTheory
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [Fintype I] {b : I → Pos E} {Q : Finset (Pos E)} {S T : Finset I}
  {F : Finset (Finset I)}

variable [LinearOrder I] [Fintype R] [LinearOrder R] {v : Columns K I R}
  (g : Switches b (edges I) Q)

def stageWeight (h : Stage F) (e : R → I) (z : E) :=
  ∑ r, top (region_ne h g {e r}) z

lemma stageWeight_step (h : Step F S) {e : R → I} {z : E}
    (o : Maximizes v (weights b z) e) :
    stageWeight g h.next e z = stageWeight g h.prev e z + rank v S * gap h g z := by
  unfold stageWeight
  simp only [fun i => region_increase h g z i,sum_add_distrib,← sum_filter]
  congr 1
  rw [sum_const,nsmul_eq_mul]
  rcases gap_or h g z with zero|sep
  · rw [zero,mul_zero,mul_zero]
  have cnt := o.high_count sep
  unfold high at cnt
  convert congrArg (fun k : ℕ => (k:ℝ) * gap h g z) cnt using 1
  congr 4

omit [LinearOrder R] in
lemma stageWeight_base (h : Stage ({univ} : Finset (Finset I))) (e : R → I) (z : E) :
    stageWeight g h e z =
      Fintype.card R * top (cap_ne b g (h.valid _ h.root)) z := by
  unfold stageWeight
  have t (i : I) : top (region_ne h g {i}) z = top (cap_ne b g (h.valid _ h.root)) z := by
    congr 1
    exact region_base ..
  simp [t]

omit [LinearOrder R] in
lemma stageWeight_last [Nonempty I] (e : R → I) (z : E) :
    stageWeight g all_stage e z =
      Fintype.card R * top g.zonotope.ne z + total (weights b z) e := by
  have t (i : I) : top (region_ne all_stage g {i}) z =
      top g.zonotope.ne z + pay (b i) z := by
    rw [← top_point (b i) z,← top_mink]
    congr 1
    rw [region_last]
    ext q; simp [mink]
  simp [stageWeight,t,sum_add_distrib,total,weights]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {ν : Measure E} (p : Price K E)

lemma stages (hp : Conic p) (law : Logistic ν) (hv : spans v) (h : Stage F) :
    ∃ f : E → ℝ, Integrable f ν ∧ cost p (pool v b Q F) = (∫ z, f z ∂ν) ∧
      ∀ z e, Maximizes v (weights b z) e → f z = stageWeight g h e z := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases c : F = {univ}
    · subst F
      have a := cap_ne b g (h.valid _ h.root)
      refine ⟨fun z => Fintype.card R * top a z,(int_top law a).const_mul _,?_,
        fun z e _ => (stageWeight_base g h e z).symm⟩
      simp only [pool,region_base,integral_const_mul]
      rw [common p v hv a,scalar_formula p hp law a]
    obtain ⟨S,hS,t⟩ := h.remove c
    obtain ⟨f,hf,eq,r⟩ := ih _ (erase_ssubset hS) t.prev
    have inc := stage_cost p hp law hv t g
    rw [insert_erase hS] at inc
    have ig := (gap_int law t g).const_mul (rank v S : ℝ)
    refine ⟨fun z => f z + (rank v S : ℝ) * gap t g z,hf.add ig,?_,?_⟩
    · rw [integral_add hf ig,integral_const_mul,← eq]
      linarith only [inc]
    intro z e o
    dsimp only
    rw [r z e o,← stageWeight_step g t o]
    congr 1
    exact insert_erase hS

def basisMax (v : Columns K I R) (hv : spans v) (b : I → Pos E) (z : E) :=
  optimum v hv (weights b z)

theorem lift_nonempty [Nonempty I] (hp : Conic p) (law : Logistic ν) (hv : spans v)
    (b : I → Pos E) :
    Integrable (basisMax v hv b) ν ∧ Φ v p b = ∫ z, basisMax v hv b z ∂ν := by
  obtain ⟨Q,g⟩ := switches_exists b (edges I)
  obtain ⟨f,hf,eq,r⟩ := stages g p hp law hv all_stage
  have e (z) : f z - Fintype.card R * top g.zonotope.ne z = basisMax v hv b z := by
    obtain ⟨a,o,h⟩ := attained_basis hv (weights b z)
    rw [r z a o,stageWeight_last,basisMax,h,add_sub_cancel_left]
  have hi := (int_top law g.zonotope.ne).const_mul (Fintype.card R : ℝ)
  rw [pool_last,common_zonotope p hp g.zonotope _ (hv.full b),present p _ _ hv,
    scalar_formula p hp law g.zonotope.ne] at eq
  rw [← funext e]
  refine ⟨hf.sub hi,?_⟩
  rw [integral_sub hf hi,integral_const_mul,← eq,add_sub_cancel_right]

end AtgCheck.Scored
