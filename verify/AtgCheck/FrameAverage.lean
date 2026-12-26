import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! A finite product of compact groups. Compare a function with its simultaneous
reflection using only the sum of squared positive drops under single reflections.
The four-point inequality, integrated against Haar measure, avoids any independence
or differentiability assumptions on the function. -/
noncomputable section
namespace AtgCheck.Frame
open MeasureTheory
open scoped Classical

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private lemma integrableC {f : G → ℝ} (h : Continuous f) :
    Integrable f (Measure.haar : Measure G) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def jump (f : G → ℝ) (a u : G) := (f u - f (a * u))^2
def drop (f : G → ℝ) (a u : G) := (max (f u - f (a * u)) 0)^2

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
lemma jump_cont {f : G → ℝ} (h : Continuous f) (a : G) : Continuous (jump f a) := by
  unfold jump
  fun_prop

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
lemma drop_cont {f : G → ℝ} (h : Continuous f) (a : G) : Continuous (drop f a) := by
  unfold drop
  fun_prop

def energy (f : G → ℝ) (a : G) := ∫ u, jump f a u ∂Measure.haar

private lemma double_drop (f : G → ℝ) (hf : Continuous f) (a : G) (ha : a*a = 1) :
    energy f a = 2 * ∫ u, drop f a u ∂Measure.haar := by
  have he : jump f a = fun u => drop f a u + drop f a (a * u) := by
    funext u
    simp only [jump, drop, ← mul_assoc, ha, one_mul]
    rcases le_total (f u) (f (a * u)) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
  have ha' := drop_cont hf a
  have h' : Continuous (fun u => drop f a (a * u)) := by fun_prop
  unfold energy
  rw [he, integral_add (integrableC ha') (integrableC h'),
    integral_mul_left_eq_self (drop f a), two_mul]

private lemma energy_mul (f : G → ℝ) (hf : Continuous f) (a b : G)
    (ha : a*a = 1) (hab : a*b = b*a) :
    energy f (a * b) ≤ energy f a + energy f b := by
  let r := jump f (a*b)
  have rC : Continuous r := jump_cont hf _
  have pt (u : G) : r u + r (a*u) ≤
      jump f a u + jump f a (b*u) + (jump f b u + jump f b (a*u)) := by
    unfold r jump
    rw [← mul_assoc (a*b) a, mul_assoc a b a, ← hab, ← mul_assoc a a, ha, one_mul,
      ← mul_assoc b a, ← hab, mul_assoc]
    nlinarith only [sq_nonneg (f u - f (a*u) - f (b*u) + f (a*(b*u)))]
  have shifted {g : G → ℝ} (h : Continuous g) (c : G) : Integrable (fun u => g (c*u)) Measure.haar :=
    integrableC (h.comp (continuous_const.mul continuous_id))
  have ra := integrableC rC
  have pa := integrableC (jump_cont hf a)
  have pb := integrableC (jump_cont hf b)
  have pa' := shifted (jump_cont hf a) b
  have pb' := shifted (jump_cont hf b) a
  have ha' : Integrable (fun u => jump f a u + jump f a (b*u)) Measure.haar := pa.add pa'
  have hb' : Integrable (fun u => jump f b u + jump f b (a*u)) Measure.haar := pb.add pb'
  have h := integral_mono (ra.add (shifted rC a)) (ha'.add hb') pt
  simp only [Pi.add_apply, integral_add ha' hb', integral_add ra (shifted rC a),
    integral_add pa pa', integral_add pb pb', integral_mul_left_eq_self] at h
  unfold energy
  unfold r at h
  linarith only [h]

variable {I : Type} [DecidableEq I]

def toggle (a : G) (s : Finset I) (i : I) := if i ∈ s then a else 1

private lemma energy_toggle [Fintype I] [SecondCountableTopology G]
    (f : (I → G) → ℝ) (hf : Continuous f) (a : G) (ha : a*a = 1) (s : Finset I) :
    energy f (toggle a s) ≤ ∑ i ∈ s, energy f (toggle a {i}) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show toggle a (∅ : Finset I) = 1 from funext fun i => by simp [toggle]]
    simp [energy, jump]
  | @insert i s hi ih =>
    have inv : (toggle a ({i} : Finset I)) * toggle a {i} = 1 := by
      ext j
      by_cases h : j = i <;> simp [toggle, h, ha]
    have comm : (toggle a {i}) * toggle a s = toggle a s * toggle a {i} := by
      ext j
      by_cases h : j = i <;> by_cases h' : j ∈ s <;> simp [toggle, h, h', hi]
    have ins : toggle a (insert i s) = toggle a {i} * toggle a s := by
      ext j
      by_cases h : j = i <;> simp [toggle, h, hi]
    rw [ins, Finset.sum_insert hi]
    exact (energy_mul f hf _ _ inv comm).trans (add_le_add le_rfl ih)

/-- The expected squared change under the diagonal action is at most twice
the worst sum of the squared downward changes in the individual coordinates. -/
lemma frame_energy [Fintype I] [SecondCountableTopology G]
    (f : (I → G) → ℝ) (hf : Continuous f) (a : G) (ha : a*a = 1)
    (B : ℝ) (h : ∀ u, ∑ i : I, drop f (toggle a {i}) u ≤ B) :
    energy f (fun _ => a) ≤ 2 * ((Measure.haar : Measure (I → G)).real Set.univ * B) := by
  have e := energy_toggle f hf a ha (Finset.univ : Finset I)
  rw [show toggle a (Finset.univ : Finset I) = (fun _ => a) from
    funext fun i => by simp [toggle]] at e
  apply e.trans
  have ht (i : I) : toggle a {i} * toggle a {i} = 1 := by
    ext j
    by_cases hji : j = i <;> simp [toggle, hji, ha]
  have hd (i : I) (_ : i ∈ (Finset.univ : Finset I)) :=
    integrableC (drop_cont hf (toggle a {i}))
  simp_rw [fun i => double_drop f hf _ (ht i)]
  rw [← Finset.mul_sum, ← integral_finsetSum _ hd]
  have hC : Continuous fun u => ∑ i : I, drop f (toggle a {i}) u :=
    continuous_finsetSum _ fun i _ => drop_cont hf _
  have step := integral_mono (integrableC hC) (integrable_const B) h
  rw [integral_const, smul_eq_mul] at step
  exact mul_le_mul_of_nonneg_left step (by norm_num)

end AtgCheck.Frame
