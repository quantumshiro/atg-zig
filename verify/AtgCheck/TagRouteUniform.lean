import AtgCheck.TagRouteClipping

/-! Uniform constants and the exact derivative in the data direction for every size of the layout. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

variable {P : Params} {x y z u v : Distances n N k} {H : ℝ}

open AtgCheck.Probe.Family

def injectData : Distances n N k := Sum.elim (fun _ => 1) (fun _ => 0)

lemma nonneg_data : 0 ≤ (injectData : Distances n N k) := by
  rintro (_|_)
  · exact zero_le_one
  · exact le_rfl

lemma bound_data (i : Item n N k) : |injectData i| ≤ 1 := by
  cases i <;> simp [injectData]

lemma mean_eq (x : Distances n N k) : innerN n injectData x = mean x := by
  simp [innerN,injectData,Fintype.sum_sum_type,mean,totalN,data]

lemma mean_top [NeZero n] :
    mean (Family.top P.atom : Distances n N k) = N := by
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp [mean,totalN,data,Family.top,Params.atom]
  field_simp

lemma uniform (P : Params) (k N : ℕ) :
    ∃ H : ℕ, ∀ n : ℕ, Box.Regular (P.atom : Item n N k → Atom) n H := by
  obtain ⟨H,e⟩ := exists_nat_gt (max (max (1+2*(k:ℝ)*N) (max (P.M+1) N))
    (max (2*(P.c+P.B N)) (1/P.c)))
  obtain ⟨a,b⟩ := max_lt_iff.mp e
  obtain ⟨d,e⟩ := max_lt_iff.mp a
  obtain ⟨f,g⟩ := max_lt_iff.mp e
  obtain ⟨j,k'⟩ := max_lt_iff.mp b
  have h : 1 ≤ (H:ℝ) := le_trans (le_add_of_nonneg_right (by positivity)) d.le
  have c : 1/(H:ℝ) ≤ P.c := by
    rw [one_div,inv_le_comm₀ (lt_of_lt_of_le zero_lt_one h) P.strong,← one_div]
    exact k'.le
  refine ⟨H,fun n => ?_⟩
  refine ⟨h,?_,?_,?_,?_⟩
  · simp [Tile,Axis]
    linarith only [mul_le_mul_of_nonneg_left d.le (Nat.cast_nonneg n)]
  · rintro (_|_)
    · exact g.le
    · exact f.le
  · rintro (_|_)
    · exact le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (P.B_nn N))
        (by norm_num)) j.le
    · exact j.le
  · rintro (_|_) <;> exact c

end AtgCheck.TagRoute
