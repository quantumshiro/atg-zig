import AtgCheck.PlatformLoopRun
import AtgCheck.PlatformFamily
import AtgCheck.PlatformDigit

/-! Install a nonempty binary catalog on the same family of boards
used for physical source calls. The archive consists of Boolean
functions of three source bits, supported on the zero tape. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge
open OAI.NumberTheory.Transcendence Tensor TensorRate TensorRate.Copy
open OAI.NumberTheory.HeckeWeil.Flats hiding Point
open StageDescent StageDescent.Series Filter Finset
open scoped Classical

namespace Dispatch
variable {F : Type} {frame : Bundle F} {b : Budget} {n : ℕ} {D : ℕ → ℕ}
  {u : Board frame (b.controller n) ((h n)^2) (T n)}
  (y : Display u.Input frame.Index (V n) (D n)) (a : b.Admits n)

theorem positive (b : Budget) (n : ℕ) : V n^4 < V n^4+2*b.z n :=
  Nat.lt_add_of_pos_right (Nat.mul_pos (by decide)
    (Nat.mul_pos (by decide : 0 < 20) (b.Epos n)))

def middle : (binary y a).Kept (b.E n) := by
  let old : Menu.Powers n := ⟨0,mem_Icc.mpr (by constructor <;> simp)⟩
  refine ⟨(old,⟨V n^4,positive b n⟩),?_⟩
  change Trim.keep (b.E n) ((V n^4:ℕ)-(V n^4:ℕ):ℤ)
  have := b.Epos n
  unfold Trim.keep
  omega

theorem selected (p : y.Port) (x : frame.Index) :
    digit y a (middle y a) p x = Dyadic.signedBit (y.graph p x) 0 := by
  change (Dyadic.residue (V n^4) (b.z n)
    (Dyadic.lift (V n^4) 0 (y.graph p x))).toNat.testBit (V n^4) = _
  rw [Dyadic.position _ _ _ _ _ (positive b n) (by simp)]
  simp only [zero_add,lt_self_iff_false,if_false,Int.toNat_natCast,Nat.sub_self]

end Dispatch

namespace Platform.Rig
open Dispatch.Loopback
variable {b : Budget} {n k : ℕ} (v : Fin (b.E n) → Euc.Space k)
  (unit : ∀ j, ‖v j‖ = 1) (D : ℕ → ℕ)

abbrev Samples (n : ℕ) := (Fin 3 → Fin ((h n)^2)) × (Word 3 → Bool)

def sampled : Platform (Euc.Space k) b D n :=
  { base b n v unit with
    board := board b n v unit
    archive := {
      State := Samples n
      graph s := Dispatch.Sample.display (board b n v unit) (D n) (2*b.E n + digits b n)
        s.1 (fun w => (s.2 w).toNat) } }

def signal (s : Samples n) : Dispatch.Sample (u:=board b n v unit) (D:=D)
    ((sampled v unit D).archive.graph s) :=
  Dispatch.Sample.build (board b n v unit) D (2*b.E n + digits b n) s.1 (fun w => (s.2 w).toNat)

theorem retained (s : Samples n) (a : b.Admits n) :
    let y := (sampled v unit D).archive.graph s
    ∀ p x, Dispatch.digit (D:=D) (u:=board b n v unit) y a
      (Dispatch.middle y a) p x = s.2 (p.2.1 ∘ s.1) := by
  intro y p x
  erw [Dispatch.selected,(signal v unit D s).same]
  change Dyadic.signedBit (s.2 (p.2.1 ∘ s.1)).toNat 0 = _
  cases s.2 (p.2.1 ∘ s.1) <;> decide

variable {D}
def run (p : Dispatch.Loopback.Plan b D n) (ready : Ready b n) (s : Samples n) :
    Installation (D:=D) (board:=board b n v unit) b n ((sampled v unit D).archive.graph s) :=
  p.install (base b n v unit) (seats b n) (chip v unit ready)
    (show 824*per b n + 12 ≤ rom b n from Nat.le_add_right ..) ready.time (p.fromSample (signal v unit D s))

theorem installation {r : Series.Rate} {c : Config r} (align : c.A = b.A)
    (margin : r.ε < c.A) (slow : Slow J (fun n => D n)) (z : ℕ) :
    ∀ᶠ n in atTop, ∀ (v : Fin (b.E n) → Euc.Space k) (unit : ∀ j, ‖v j‖ = 1) j,
      (sampled v unit D).Install c j z ∧
      ∀ s, (sampled v unit D).Fits c j z (some s) := by
  filter_upwards [generated b slow,eventual b,e_eq c.A,eventually_gt_atTop 0,
    fit (k:=k) (b:=b) (c:=c) align z] with n hp ready eq pos fits v unit j
  constructor
  · intro i f
    cases i with
    | none => exact ((sampled v unit D).smaller margin pos eq f).elim
    | some s => exact ⟨run v unit hp.some ready s⟩
  intro s
  have h₀ := fits v unit D j (save v unit none)
  exact ⟨h₀.size,h₀.switches,h₀.broadcast⟩

end Platform.Rig
end AtgCheck.Feedback.Bridge
