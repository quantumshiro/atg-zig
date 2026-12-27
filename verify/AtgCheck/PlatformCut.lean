import AtgCheck.PlatformImage

/-! Second compression for terms entirely in the high error lattice.
Every old exponent is accounted for, including the most negative one.
The pass still has to produce a real equality program on the RAM. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge
open OAI.NumberTheory.Transcendence TensorRate TensorRate.Copy
open OAI.NumberTheory.HeckeWeil.Flats
open StageDescent StageDescent.Series Finset Filter
open scoped Classical

namespace Dispatch
variable {F : Type} {frame : Bundle F} {b : Budget} {n : ℕ} {D : ℕ → ℕ}
  {u : Board frame (b.controller n) ((h n)^2) (T n)}
  (y : Display u.Input frame.Index (V n) (D n))

def modulus (b : Budget) (n : ℕ) : ℤ := 2^(V n ^ 4 + 2*b.z n)

def High := ∀ i p x, modulus b n ∣ y.term i p x

def cut : Catalog y.Port frame.Index where
  Setting := Empty
  bits := 0
  code := ⟨Empty.elim,fun i => i.elim⟩
  old := Empty.elim
  shift := Empty.elim
  jobs := Empty.elim

theorem cutPass (adm : b.Admits n) (big : High (D:=D) y) :
    Nonempty (Passes y.graph (cut (D:=D) y) (V n) (b.m n+1+y.a.bits) (b.z n)) := by
  obtain ⟨p⟩ := pass (D:=D) y adm
  refine ⟨{p with last := ?_}⟩
  intro j port x hj
  rw [p.last j port x hj,binary,← Dyadic.entry y.graph (room adm) _ _ _ hj]
  have div : modulus b n ∣ y.graph port x := by
    exact dvd_sum (fun _ _ => big _ _ _)
  have e : Dyadic.number y.graph n (b.z n) j port x = 0 :=
    Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right div _)
  rw [e]
  unfold Catalog.entry
  let _ : IsEmpty (cut (D:=D) y).Setting := inferInstanceAs (IsEmpty Empty)
  rw [Fintype.sum_empty]
  simp [Dyadic.scaled]

end Dispatch

namespace Platform.Rig
variable {b : Budget} {n k : ℕ}
  (v : Fin (b.E n) → Euc.Space k) (unit : ∀ j, ‖v j‖ = 1) {D : ℕ → ℕ}

def second (ready : Ready b n) (adm : b.Admits n)
    (y : Display (board b n v unit).Input (base b n v unit).frame.Index (V n) (D n))
    (big : Dispatch.High (u:=board b n v unit) (D:=D) y) :
    Dispatch.Second (u:=board b n v unit) (D:=D) b n y where
  catalog := Dispatch.cut (D:=D) (u:=board b n v unit) y
  traffic i := Empty.elim i
  pass := (Dispatch.cutPass (D:=D) (u:=board b n v unit) y adm big).some
  placement := Bank.layoutFor (base b n v unit) (seats b n) (D₁:=D) (y:=y)
    (Dispatch.cut (D:=D) (u:=board b n v unit) y) (Nat.zero_le _)
    (chip v unit ready) (Nat.le_add_right ..) ready.time (fun i => Empty.elim i.val)
  tests _ _ _ i := Empty.elim i.val

def lifted (D : ℕ → ℕ) : Platform (Euc.Space k) b D n :=
  { base b n v unit with
    board := board b n v unit
    archive := {
      State := Image v unit
      graph z := scalar (2*b.E n + digits b n) (V n) (D n)
        (fun p x => Dispatch.modulus b n * (z p x).val) } }

theorem targets (D : ℕ → ℕ) {r : Rate} (c : Config r) :
    ∀ᶠ n in atTop, ∀ (v : Fin (b.E n) → Euc.Space k) (unit : ∀ j, ‖v j‖ = 1) j z,
      (lifted v unit D).Targets c j z := by
  filter_upwards [eventual b,b.admits] with n w adm v unit j z i _
  refine ⟨second v unit (D:=D) w adm _ ?_⟩
  intro d p x
  have e := (((lifted v unit D).archive.graph i).integer d p x).choose_spec
  have eq : ((Dispatch.modulus b n * (i p x).val:ℤ):ℝ) =
      (((lifted v unit D).archive.graph i).term d p x:ℝ) := e
  exact ⟨(i p x).val,(Int.cast_injective eq).symm⟩

end Platform.Rig
end AtgCheck.Feedback.Bridge
