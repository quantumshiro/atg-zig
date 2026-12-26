import AtgCheck.FeedbackPremises

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

open StageDescent.Series
namespace Budget

/-! Section 15, with the old frame as the only flat used in the
price obstruction. The uniform threshold is chosen before the
advice, public settings, local programs and read-only source. -/

variable (b : Budget) {f : ℕ → ℝ} {δ : ℝ}

lemma path_cost (loss : Spare f b.X) : ∀ᶠ n in atTop,
    (2:ℝ)^(b.X n+f n) ≤ (2:ℝ)^(9*b.E n) := by
  filter_upwards [b.eventual,loss.le] with n g h
  rw [←Real.rpow_natCast,Nat.cast_mul,Nat.cast_ofNat]
  have k : 100*(b.limit n:ℝ) < b.E n := by exact_mod_cast g.sparse
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by linarith only [k,g.range.2.2,h,Nat.cast_nonneg (α:=ℝ) (b.limit n)])

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]

/-- No family of controllers, elementary factors and compressed
graphs can meet all three local requirements for large h. -/
theorem impossible (flat : AdmitsRationalPrice F) (u : ℕ) (d : 0 < δ)
    (g : 512*Poles.ceiling F < δ*2^b.r) (loss : Spare f b.X) :
    ∀ᶠ n in atTop, IsEmpty (Premises F b u n δ (f n)) := by
  filter_upwards [b.admits,b.gap d Poles.positive g,b.path_cost loss,
    b.barrier (Δ:=Poles.ceiling F) u d] with n a gap paths bound
  refine ⟨fun r => bound.not_ge (r.diagonal flat gap.1 gap.2 (fun q =>
    ⟨a.old,r.comparison q,fun x => ?_⟩))⟩
  exact_mod_cast (r.paths q x).trans paths

/-- The one-step implication for a next-dimensional space G. Its
premise is exactly the local construction in the absence of that
flat. It is enough to construct it on a cofinal sequence of n. -/
theorem next {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]
    (flat : AdmitsRationalPrice F) (u : ℕ) (d : 0 < δ)
    (g : 512*Poles.ceiling F < δ*2^b.r) (loss : Spare f b.X)
    (make : ¬ AdmitsRationalPrice G →
      ∃ᶠ n in atTop, Nonempty (Premises F b u n δ (f n))) :
    AdmitsRationalPrice G := by
  by_contra h
  obtain ⟨n,⟨r⟩,bad⟩ := ((make h).and_eventually (b.impossible flat u d g loss)).exists
  exact bad.false r

end Budget
end AtgCheck.Feedback
