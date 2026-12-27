import AtgCheck.PlatformBoundary

/-! An accelerator that only rounds the network cannot be installed,
even if every chip has ample space and every digit can be computed.
Self-application forces a nontrivial correction. No price assumption. -/
noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor TensorRate TensorRate.Copy
open StageDescent Finset StageDescent.Series Filter
open scoped Classical

variable {F X A : Type} {s : Size} {L : Layout F X}

theorem Controller.transport (c : Controller L A s) (cap : s.bits ≤ 800*s.E)
    {u v : A → X → ℝ} (near : ∀ i x, Close (920*s.E) (920*s.E) (u i x) (v i x))
    (x : X) : Close (20*s.E) (19*s.E) (c.Z u x) (c.Z v x) := by
  simp only [Controller.Z,AtgCheck.Rail.weighted,Finset.sum_apply]
  apply Close.total c.count.le
  intro t
  rw [mul_comm (c.entry u t x),mul_comm (c.entry v t x)]
  have e := abs_le.mp (c.shift t.1)
  unfold Controller.shiftAt
  exact (near (c.point t) (c.perm t.1 x)).shift (p':=20*s.E) (q':=s.bits + 19*s.E) (c.exponent t.1) (by omega) (by omega)

theorem correction {frame : Bundle F} {c : Controller frame.layout A s}
    {u v : A → frame.Index → ℝ} {result : frame.Index → ℝ}
    (cap : s.bits ≤ 800*s.E)
    (identity : c.Z u = frame.Y ℝ + result)
    (second : ∀ x, Close (20*s.E) (19*s.E) (result x) (c.Z v x)) :
    ¬ ∀ i x, Close (920*s.E) (920*s.E) (u i x) (v i x) := by
  intro first
  have pos := s.pos
  have bad (x) : Close (4*s.E) (4*s.E) (frame.Y ℝ x) 0 := by
    have t := ((c.transport cap first x).weaken (p':=4*s.E) (q':=4*s.E+1)
      (by omega) (by omega)).triangle ((second x).symm.weaken (by omega) (by omega))
    rw [identity,Pi.add_apply] at t
    simpa [Close] using t
  choose G hg hl using bad
  exact Poles.nonzero (K:=ℝ) (b:=frame) (Z:=0) pos hg hl rfl

namespace Bridge
variable {b : Budget} {n : ℕ} {D : ℕ → ℕ}

theorem Installation.requires_correction (b : Budget) {D : ℕ → ℕ}
    (slow : Slow J (fun n => D n)) :
    ∀ᶠ n in atTop, ∀ {F : Type} {frame : Bundle F}
      {u : Board frame (b.controller n) ((h n)^2) (T n)}
      (y : Display u.Input frame.Index (V n) (D n)),
      (∀ p x, Close (920*b.E n) (920*b.E n) (network u.devices p x) (y.a.value p x)) →
      IsEmpty (Installation (D:=D) (board:=u) b n y) := by
  filter_upwards [b.admits,b.eventual,b.reserve.le,b.branch,b.path_cost (allowance_small b slow)]
    with n adm ok short branch cost F frame u y near
  refine ⟨fun w => ?_⟩
  have cap : (b.controller n).bits ≤ 800*b.E n := by
    have m : b.m n+1 ≤ b.E n := by exact_mod_cast short
    change b.m n+1+b.limit n ≤ _
    have := ok.sparse
    omega
  have h : (w.cpu.plan w.code).Compression := by
    refine ⟨adm.old,w.engine.boot.comparison w.reduced adm.old w.code,fun x => ?_⟩
    exact_mod_cast (w.capacity.cost branch y.short (w.cpu.main w.code) x).trans cost
  exact correction cap w.identity ((w.cpu.plan w.code).compressed h) near

end Bridge
end AtgCheck.Feedback
