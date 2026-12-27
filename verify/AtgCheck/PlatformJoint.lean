import AtgCheck.PlatformCorrection
import AtgCheck.PlatformSourceBoard
import AtgCheck.PlatformCut

/-! The same RAM can accept both constructions separately. The
rounded boot network is an explicit counterexample to combining them. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Platform.Rig
open OAI.NumberTheory.Transcendence TensorRate TensorRate.Copy
open OAI.NumberTheory.HeckeWeil.Flats hiding Point
open StageDescent StageDescent.Series Finset Filter
open AtgCheck.Probe AtgCheck.Probe.Dyadic Subdivision
open AtgCheck.TagRoute.Hardware
open scoped Classical

variable {b : Budget} {n k : ℕ} (v : Fin (b.E n) → Euc.Space k)
  (unit : ∀ j, ‖v j‖ = 1) {r : Rate} {c : Config r} {D : ℕ → ℕ}

theorem accuracy (D : ℕ → ℕ) (p y) :
    Close (2048*b.E n) (2048*b.E n) (network (board b n v unit).devices p y)
      (((store v unit D).archive.graph (save v unit none)).a.value p y) := by
  have t := Islands.bridge (Dyadic.reduce 0 (Nat.mul_pos (by decide : 0 < 2048)
    (b.Epos n)) (integer v unit none p y)).some.near
  rw [←digit_eq] at t
  have eq := original v unit D (some (save v unit none)) p y
  refine Eq.rec (motive:=fun z _ =>
    Close (2048*b.E n) (2048*b.E n) (network (board b n v unit).devices p y) z) ?_ eq.symm
  rw [(board b n v unit).value]
  simpa [integer,Dyadic.scaled,save] using t

theorem fit (align : c.A = b.A) (z : ℕ) :
    ∀ᶠ n in atTop, ∀ (v : Fin (b.E n) → Euc.Space k) (unit : ∀ j, ‖v j‖ = 1)
      (D : ℕ → ℕ) j i, (store v unit D).Fits c j z (some i) := by
  filter_upwards [b.eventual,switch_size r c.A z,replicas 0 b.K,
    (hp_top r.half).eventually (eventually_ge_atTop 4098)] with n ok size rep hi v unit D j i
  refine ⟨?_,Nat.zero_le _,rep 0 (Nat.zero_le _)⟩
  apply le_trans _ size
  apply add_le_add_left
  change ((2*b.E n + digits b n:ℕ):ℝ) ≤ _
  rw [Rate.target,align]
  apply le_trans _ (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
  have h : (b.E n:ℝ) ≤ e b.A n := by exact_mod_cast ok.valid.upper
  unfold digits
  push_cast
  linarith

theorem blocked (align : c.A = b.A) (z : ℕ) (slow : Slow J (fun n => D n)) :
    ∀ᶠ n in atTop, ∀ (v : Fin (b.E n) → Euc.Space k) (unit : ∀ j, ‖v j‖ = 1) j,
      (store v unit D).Fits c j z (some (save v unit none)) ∧
      IsEmpty (Dispatch.Second (D:=D) (u:=board b n v unit) b n
        ((store v unit D).archive.graph (save v unit none))) ∧
      ¬ (store v unit D).Targets c j z := by
  filter_upwards [fit (k:=k) align z,Installation.requires_correction b slow,
    Dispatch.eventual b] with n fits no win v unit j
  have f := fits v unit D j (save v unit none)
  have bad := no (u:=board b n v unit) ((store v unit D).archive.graph (save v unit none))
    (fun p x => (accuracy v unit D p x).weaken (by omega) (by omega))
  exact ⟨f,⟨fun w => bad.false (w.install win)⟩,
    fun ok => bad.false ((ok _ f).some.install win)⟩

end AtgCheck.Feedback.Bridge.Platform.Rig
