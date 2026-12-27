import AtgCheck.PlatformCompile

/-! Negative controls for the two platform predicates. These test the
scope of the definitions independently of any next-flat proof. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset StageDescent.Series
open scoped Classical Topology

open AtgCheck.Probe AtgCheck.Probe.Dyadic Subdivision
open AtgCheck.TagRoute.Hardware
variable {k W l : ℕ} [NeZero k] [NeZero l] {P : Params} {K : Kit P k W l}
  {C : ClockFor K} {r : Series.Rate} {c : Config r} {b : Budget}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {D : ℕ → ℕ} {n L H m j : ℕ} {g : Geometry}

namespace Platform.Limits
variable (a : Platform F b D n)

def emptyArchive : Platform F b D n :=
  { a with archive := ⟨Empty, Empty.elim⟩ }

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem noStorage (margin : r.ε < c.A) (pos : 0 < n)
    (eq : e c.A n * StageDescent.Series.H c.A n = T n * V n)
    (align : c.A = b.A) (ok : b.Aligned n) {z u : ℕ}
    (t : Threshold c g (Poles.ceiling F) b.K z j u n)
    (route : Covers C r.κ L H m n) :
    ¬(emptyArchive a).Supply c g j C L H m := by
  intro s
  obtain ⟨i,_⟩ := (emptyArchive a).successor margin pos eq align ok t route s
  exact Empty.elim i

def tiny : Platform F b D n :=
  let board := { a.board with commands := 1, nonempty := by decide }
  { a with board := board, archive := {
      State := Unit
      graph _ := {
        size := 0
        occupied := 0
        a := {
          Desc := Empty
          bits := 0
          code := ⟨Empty.elim,fun i => i.elim⟩
          power := Empty.elim
          bound i := i.elim
          term := Empty.elim }
        short := Nat.zero_le _
        integer i := i.elim } } }

omit [NeZero k] [NeZero l] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem tooSmall (c : Config r) (b : Budget) (z : ℕ) :
    ∀ᶠ n in atTop, ∀ (a : Platform F b D n) (j : ℕ), ¬(tiny a).Install c j z := by
  filter_upwards [switch_size r c.A z,replicas 0 b.K] with n size rep a j install
  have fit : (tiny a).Fits c j z (some ()) := by
    refine ⟨?_,Nat.zero_le _,rep 0 (Nat.zero_le _)⟩
    change (↑(0:ℕ):ℝ) + _ ≤ _
    apply le_trans _ size
    exact add_le_add_left (by simp only [Nat.cast_zero,Rate.target]
                              exact mul_nonneg (Nat.cast_nonneg _) hp_pos.le) _
  exact (by decide : ¬(12 ≤ (1:ℕ))) ((tiny a).capacity install fit).1

end Platform.Limits
end AtgCheck.Feedback.Bridge

#print axioms AtgCheck.Feedback.Bridge.Platform.Limits.noStorage
#print axioms AtgCheck.Feedback.Bridge.Platform.Limits.tooSmall
