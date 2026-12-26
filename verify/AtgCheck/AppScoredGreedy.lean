import AtgCheck.AppScoredConfidence
import AtgCheck.AppGreedy

/-! A finite greedy certificate. Equality of the rank counts at
each distinct input weight suffices even with ties or negative scores. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable [Fintype R] [Fintype I] {v : Columns K I R} {w : I → ℝ} {e : R → I}

def multiplicity (e : R → I) (i : I) : ℝ := ∑ r, if e r = i then 1 else 0

lemma multiplicity_total (e : R → I) : (∑ i, multiplicity e i) = Fintype.card R := by
  unfold multiplicity
  rw [sum_comm]
  simp

lemma weighted_total (e : R → I) (w : I → ℝ) :
    (∑ i, multiplicity e i * w i) = total w e := by
  simp only [multiplicity,sum_mul]
  rw [sum_comm]
  simp [total,ite_mul]

omit [Fintype I] in
lemma count_high (e : R → I) (S : Finset I) :
    ∑ i ∈ S, multiplicity e i = ((high e S).card:ℝ) := by
  unfold multiplicity
  rw [sum_comm]
  simp [high]

def weakTop (w : I → ℝ) (i : I) := univ.filter (fun j => w i ≤ w j)

lemma weak_sep (w : I → ℝ) (i : I) : Separates w (weakTop w i) := by
  intro a ha b hb
  simp only [weakTop,mem_filter,mem_univ,true_and,not_le] at ha hb
  exact hb.trans_le ha

lemma match_level (w : I → ℝ) (t : ℝ) (h : (Abelian.above w t).Nonempty) :
    ∃ i, Abelian.above w t = weakTop w i := by
  obtain ⟨i,g,l⟩ := exists_min_image _ w h
  refine ⟨i,?_⟩
  ext j
  refine ⟨fun d => mem_filter.mpr ⟨mem_univ _,l j d⟩,fun d => mem_filter.mpr ?_⟩
  exact ⟨mem_univ _,((mem_filter.mp g).2.trans_le (mem_filter.mp d).2)⟩

def Greedy (v : Columns K I R) (w : I → ℝ) (e : R → I) : Prop :=
  LinearIndependent K (v ∘ e) ∧ ∀ i, (high e (weakTop w i)).card = rank v (weakTop w i)

theorem greedy_iff [LinearOrder R] (hv : spans v) : Greedy v w e ↔ Maximizes v w e := by
  refine ⟨fun h => ?_,fun g => ⟨g.lin,fun _ => g.high_count (weak_sep w _)⟩⟩
  refine ⟨h.1,fun f hf => ?_⟩
  cases isEmpty_or_nonempty I with
  | inl _ =>
    have : f = e := Subsingleton.elim _ _
    exact this ▸ le_rfl
  | inr _ =>
    obtain ⟨a,g,_⟩ := attained_basis hv w
    refine (g.best _ hf).trans ?_
    rw [← weighted_total,← weighted_total]
    refine Abelian.by_thresholds w _ _ (by simp only [multiplicity_total]) fun t => ?_
    by_cases l : (Abelian.above w t).Nonempty
    · obtain ⟨i,q⟩ := match_level w t l
      rw [q,count_high,count_high,h.2,g.high_count (weak_sep w _)]
    simp [not_nonempty_iff_eq_empty.mp l]

end AtgCheck.Scored
