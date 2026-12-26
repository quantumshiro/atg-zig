import AtgCheck.SequencePrice

/-! Summands may use different wire bundles. Even the selected largest
summand need not have a nonzero image under the restriction. -/
noncomputable section
namespace AtgCheck.PerCopy
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology

variable {E K : Type}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable [Nontrivial E] [RCLike K]

variable {b : Bundle E} {s : Finset E} (x : Sequence b K)

namespace Sequence

/-- A decomposition of every approximant into a nonempty menu of
restrictions. The sources may even be arbitrary shared products. -/
structure Menu (x : Sequence b K) where
  m : ℕ → ℕ
  pos (n) : 0 < m n
  source : ∀ n, Fin (m n) → Bundle E
  term : ∀ n, Fin (m n) → (copies b n).Index → K
  sum (n) : x.Z n = ∑ i, term n i
  res (n i) : (tensorObj (source n i).layout ((source n i).Y K)).Res
    (tensorObj (copies b n).layout (term n i))
  sublinear : Tendsto (fun n => bits (Fin (m n)) / n) atTop (𝓝 0)

variable {x} (m : Menu x)
def Menu.maxWeight (n : ℕ) :=
  letI : NeZero (m.m n) := ⟨(m.pos n).ne'⟩
  Finset.univ.sup' Finset.univ_nonempty (fun i => (m.source n i).charge W)

lemma Menu.upper (hb : b.On s) (n : ℕ) (nz : x.Z n ≠ 0) :
    x.value n ≤ m.maxWeight n + W s * bits (Fin (m.m n)) := by
  let := High.patch
  have c := High.basics.all K E
  obtain ⟨p,ep⟩ := c.attains (c.exists_spatial ⟨selectPrice E,selected_distance E⟩)
    (tensorObj (copies b n).layout (x.Z n))
  have price (i : Fin (m.m n)) :
      Fits p.1 (tensorObj (copies b n).layout (m.term n i)) (m.maxWeight n) := by
    apply Fits.res _ (m.res n i)
    intro _
    rw [c.ideal]
    exact Finset.le_sup' (f := fun i => (m.source n i).charge W) (Finset.mem_univ i)
  have cost := Fits.sum price (Bundle.On.supp (on b hb n))
  rw [← m.sum n, p.wid_eq] at cost
  rw [value,← ep]
  exact cost (tensorObj_ne.mpr nz)

/-- Both conclusions of Corollary 1.2 now follow from the error
decomposition and convergence in the statement. -/
theorem Menu.lower_bound (hb : b.On s) :
    (b.charge W : EReal) ≤ liminf (fun n : ℕ => ((m.maxWeight n / n : ℝ) : EReal)) atTop := by
  apply lower (z := x.value) (mul_nonneg Metric.diam_nonneg (bits_nonneg b.Index))
    (W_nonneg s) x.rel_nonneg (fun n => Nat.cast_nonneg (x.B n)) x.positive
    x.small x.sparse m.sublinear (Eventually.of_forall fun n hn => (x.at_power hb n hn).2)
  filter_upwards [x.eventually_low] with n hn
  exact m.upper hb n (x.at_power hb n hn).1

end Sequence
end AtgCheck.PerCopy
