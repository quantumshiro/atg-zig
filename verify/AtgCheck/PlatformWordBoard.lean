import AtgCheck.PlatformWordRecipe
import AtgCheck.PlatformSampled

/-! Install a Boolean function with no bound on how many source
positions it reads. Count the header, jobs and local instructions.
Generating the public list of accepting words can take exponential time. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Platform.Rig
open OAI.NumberTheory.Transcendence TensorRate TensorRate.Copy
open OAI.NumberTheory.HeckeWeil.Flats hiding Point
open StageDescent StageDescent.Series Filter Finset
open scoped Classical

variable {b : Budget} {n k : ℕ} (v : Fin (b.E n) → Euc.Space k)
  (unit : ∀ j, ‖v j‖ = 1) (D : ℕ → ℕ)

abbrev Predicate (n : ℕ) := Word ((h n)^2) → Bool

def truth : Platform (Euc.Space k) b D n :=
  { base b n v unit with
    board := board b n v unit
    archive := {
      State := Predicate n
      graph f := Dispatch.Sample.wordDisplay (board b n v unit) (D n) (2*b.E n + digits b n)
        (fun w => (f w).toNat) } }

theorem correct (f : Predicate n) (p x) :
    Display.graph (u:=board b n v unit) ((truth v unit D).archive.graph f) p x = (f p.2.1).toNat :=
  Dispatch.Sample.wordValue (board b n v unit) (D n) (2*b.E n + digits b n)
    (fun w => (f w).toNat) p x

variable {D}
def execute (p : Dispatch.Loopback.Plan b (Dispatch.Source.budget D) n)
    (ready : Ready b n) (header : Menu.width n ((h n)^2) ≤ b.D n) (f : Predicate n) :
    Installation (D:=D) (board:=board b n v unit) b n ((truth v unit D).archive.graph f) :=
  p.install (D:=D) (base b n v unit) (seats b n) (chip v unit ready)
    (show 824*per b n + 12 ≤ rom b n from Nat.le_add_right ..) ready.time
    (Dispatch.Source.recipe (D:=D) (u:=board b n v unit)
      ((truth v unit D).archive.graph f) f p header (correct v unit D f))

theorem installed {r : Series.Rate} {c : Config r} (align : c.A = b.A)
    (margin : r.ε < c.A) (slow : Slow J (fun n => D n)) (z : ℕ) :
    ∀ᶠ n in atTop, ∀ (v : Fin (b.E n) → Euc.Space k) (unit : ∀ j, ‖v j‖ = 1) j,
      (truth v unit D).Install c j z ∧
      ∀ s, (truth v unit D).Fits c j z (some s) := by
  filter_upwards [Dispatch.Source.ready b slow,eventual b,e_eq c.A,eventually_gt_atTop 0,
    fit (k:=k) (b:=b) (c:=c) align z] with n hp ready eq pos fits v unit j
  constructor
  · intro i f
    cases i with
    | none => exact ((truth v unit D).smaller margin pos eq f).elim
    | some s => exact ⟨execute v unit hp.1.some ready hp.2 s⟩
  intro s
  have h₀ := fits v unit D j (save v unit none)
  exact ⟨h₀.size,h₀.switches,h₀.broadcast⟩

end AtgCheck.Feedback.Bridge.Platform.Rig
