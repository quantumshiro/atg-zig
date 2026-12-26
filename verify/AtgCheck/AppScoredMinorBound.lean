import AtgCheck.AppScoredMinorSector

/-! Spectral bounds for minors of A ⊗ I, including the shear. The
real-valued inequality uses a nonzero tensor. Giving the zero tensor
the extended logarithmic value bottom yields a uniform inequality. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable [Fintype I] [LinearOrder I] (A : Matrix I I K) (r c : Bounds I n)
  (p : Rates K E) (b : Twice I → Pos E)

lemma augment_span : spans (augment A) := by
  refine spans.of_comp (v := augment A) (fun i => toLex (false,i)) ?_
  have e : augment A ∘ (fun i => toLex (false,i)) = (Pi.basisFun K I : Columns K I I) := by
    funext i j
    simp [augment,both,collect,Pi.basisFun_apply,Pi.single_apply]
  rw [e]
  exact (Pi.basisFun K I).span_eq

omit [Fintype I] [LinearOrder I] in
lemma rate_res {a z : Obj K E} (h : a.Res z) : p z ≤ p a := by
  obtain ⟨_,_,σ,_,_,q,e⟩ := p.big
  rw [← e,← e]
  exact q.res (h.base σ)

theorem minor_price (x : Twice I → E) :
    p (minorObject A r c x) = p (object (determinant (augment A)) x n (minorKey r c)) :=
  le_antisymm (rate_res p (minor_restriction A r c x)) (rate_res p (minor_recover A r c x))

lemma minor_live (x : Twice I → E) :
    minorObject A r c x ≠ 0 ↔ Live (determinant (augment A)) n (minorKey r c) := by
  rw [← live_object _ x]
  exact ⟨(minor_restriction A r c x).ne, (minor_recover A r c x).ne⟩

def logPrice (p : Rates K E) (x : Obj K E) : WithBot ℝ :=
  if x = 0 then ⊥ else ↑(Real.log 2 * p x)

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
open MeasureTheory
variable {ν : Measure E} (hp : p.d = dist) (law : Logistic ν)

include hp law

theorem minor_bounds (hn : 0 < n)
    (live : minorObject A r c (fun i => (b i).1) ≠ 0) :
    Real.log 2 * p (minorObject A r c (fun i => (b i).1)) ≤
      M (augment A) p b n - score (fun i => (b i).2) (minorKey r c) ∧
    M (augment A) p b n - score (fun i => (b i).2) (minorKey r c) ≤
      n * meanBasis ν _ (augment_span A) b - score (fun i => (b i).2) (minorKey r c) := by
  rw [minor_price]
  exact ⟨le_sub_iff_add_le.mpr
    (rated_le p (augment_span A) b ((minor_live A r c _).mp live)),
    sub_le_sub (sub_nonneg.mp
      ((scored_exterior p hp law (augment_span A) b).2.2 n hn).1) le_rfl⟩

theorem minor_bound (hn : 0 < n) :
    logPrice p (minorObject A r c (fun i => (b i).1)) ≤
      ↑(n * meanBasis ν _ (augment_span A) b - score (fun i => (b i).2) (minorKey r c)) := by
  unfold logPrice
  split
  · exact bot_le
  next h =>
    obtain ⟨a,g⟩ := minor_bounds A r c p b hp law hn h
    exact WithBot.coe_le_coe.mpr (a.trans g)

end AtgCheck.Scored
