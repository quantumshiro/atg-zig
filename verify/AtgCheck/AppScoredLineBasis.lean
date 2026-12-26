import AtgCheck.AppScoredLine

/-! A finite upper envelope certificate identifies the full
one-dimensional expectation and the B.1 finite interval. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

namespace Envelope
open MeasureTheory
variable [Fintype R] {v : Columns K I R} {b : I → Pos ℝ} {a : Line} {u : List Line}

def candidate (b : I → Pos ℝ) (e : R → I) : Line :=
  ⟨∑ r, (b (e r)).1,∑ r, (b (e r)).2⟩

lemma candidate_eval (b : I → Pos ℝ) (e : R → I) (z : ℝ) :
    (candidate b e).atZ z = total (weights b z) e := by
  simp [Line.atZ,candidate,total,weights,pay,sum_mul,sum_add_distrib]

structure Certified (v : Columns K I R) (b : I → Pos ℝ) (a : Line) (u : List Line) : Prop where
  convex : valid a u
  listed : ∀ x ∈ a::u, ∃ e : R → I, LinearIndependent K (v ∘ e) ∧ candidate b e = x
  dominates : ∀ e : R → I, LinearIndependent K (v ∘ e) →
    ∃ x ∈ a::u, ∃ y ∈ a::u, Below (candidate b e) x y

variable [Fintype I] (hv : spans v)

lemma Certified.exact_max (h : Certified v b a u) :
    basisMax v hv b = roof a u := by
  funext z
  refine le_antisymm (optimum_le hv _ (fun e g => ?_)) ?_
  · obtain ⟨x,hx,y,hy,p⟩ := h.dominates e g
    rw [← candidate_eval]
    exact (p.bound z).trans (max_le (under hx z) (under hy z))
  obtain ⟨x,hx,t⟩ := peak a u z
  obtain ⟨e,g,rfl⟩ := h.listed x hx
  rw [t,candidate_eval]
  exact total_le hv _ g

theorem scored_line [LinearOrder I] [LinearOrder R] (r : Rates K ℝ) (hr : r.d = dist)
    (h : Certified v b a u) :
    ScoredLimit b (M v r b) (value a u) := by
  obtain ⟨_,_,_,_,_,p,g⟩ := r.big
  obtain ⟨q,_,hq,_⟩ := bracket p ((funext fun x => funext fun y => g.d x y).trans hr)
  obtain ⟨e,li,_⟩ := h.listed a (List.mem_cons_self ..)
  have hv : spans v := by
    apply eq_top_iff.mpr
    rw [← li.span_eq_top_of_card_eq_finrank' (by simp)]
    exact Submodule.span_mono (Set.range_comp_subset_range _ _)
  have l := Mixture.scored_explicit hv b r hr
  rw [meanBasis,h.exact_max hv,(integral hq Mixture.logistic_vector h.convex).2] at l
  exact l

end Envelope
end AtgCheck.Scored
