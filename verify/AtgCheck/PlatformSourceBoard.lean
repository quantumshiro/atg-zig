import AtgCheck.PlatformSignal
import AtgCheck.PlatformImage

/-! Compilation in the coefficient-function archive. Each layer is a
physical gather followed by a local count. The archive stores one
residue per exterior argument, with the same interpreter at each height. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Platform.Rig
open OAI.NumberTheory.Transcendence TensorRate TensorRate.Copy
open OAI.NumberTheory.HeckeWeil.Flats hiding Point
open AtgCheck.TagRoute.Call.Center
open StageDescent StageDescent.Series Finset Filter
open AtgCheck.Probe AtgCheck.Probe.Dyadic Subdivision
open AtgCheck.TagRoute.Hardware
open scoped Classical

variable {b : Budget} {n k : ℕ} (v : Fin (b.E n) → Euc.Space k)
  (unit : ∀ j, ‖v j‖ = 1) {r : Rate} {c : Config r} {D : ℕ → ℕ}
  (h : Room b c k n) (x : Option (Image v unit))

def save : Image v unit := fun p y => digit b n (integer v unit x p y)

def counts (p : (board b n v unit).Input) (y : Point (b.E n)) := tally (save v unit x p y)

include h in
theorem fits (Y : ℕ) :
    2*b.E n + digits b n ≤ start c.A r.a r.κ n Y := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  exact h.enough.trans ((mul_le_mul_of_nonneg_right (lowerD (a:=r.a) (Nat.cast_nonneg Y))
    hp_pos.le).trans (Nat.le_ceil _))

variable (g : Geometry) (a : c.Valid n) (rails : Rails c.A n (b.E n))
include h in
theorem stage (Y i : ℕ) (hi : i < a.schedule.J) :
    Nonempty (TagRoute.Call.Protocol.Invocation k (a.schedule.g i)
      (width r.κ (a.schedule.g i)) (TagRoute.Call.Center.frame v).layout g
      (c.params rails Y (Nat.cast_nonneg _)) i
      (signal (par:=c.params rails Y (Nat.cast_nonneg _)) (counts v unit x))
      (signal (par:=c.params rails Y (Nat.cast_nonneg _)) (counts v unit x))) := by
  obtain ⟨lo,fee,t,low,high⟩ := jobs a h.wide h.small rails Y hi
  let p := c.params rails Y (Nat.cast_nonneg _)
  have z := (p.pos.trans_le p.floor).trans_le (volume.lower p.base i)
  have cap : 2^(2*b.E n)*Fintype.card (Digit b n) ≤ 2^(p.C*volume p.base i) := by
    rw [Fintype.card_fin,←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    exact ((fits h Y).trans (volume.lower ..)).trans (Nat.le_mul_of_pos_left _ h.positive)
  exact ⟨invoke (par:=p) (i:=i) v g (counts v unit x) (fun _ _ _ => bound _ _)
    cap unit (Fin t) (z.trans_le low) lo fee (by rw [Fintype.card_fin]) low high⟩

/- Each emitted layer pays for the tagged volume, both endpoints
of every rail and all bits indexing the coefficient paths. -/
include h in
theorem charge (Y i : ℕ) (U : ℕ) (hi : U ≤ 2*budget c.A r.a r.κ n Y i) :
    U + 2*b.E n + (2*b.E n + digits b n) ≤ budget c.A r.a r.κ n Y (i+1) := by
  have cap := (fits h Y).trans (volume.lower _ i)
  unfold budget at *
  rw [volume.step]
  omega

def used (c : Config r) (n Y i : ℕ) :=
  ∑ j ∈ range (i+1), budget c.A r.a r.κ n Y j

include h in
theorem storage (Y i : ℕ) : 2*b.E n + digits b n ≤ used c n Y i := by
  apply le_trans _ (single_le_sum (f:=budget c.A r.a r.κ n Y) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (Nat.succ_pos i)))
  rw [budget,volume.init]
  exact fits h Y

variable {W l : ℕ} [NeZero k] [NeZero l] {P : Params} {K : Kit P k W l}
  (C : ClockFor K) (L H m : ℕ)

def machine (D : ℕ → ℕ) :
    Machine (store v unit D) c g a rails x C L H m where
  State _ := Unit
  value _ _ := signal (par:=c.params rails 0 le_rfl) (counts v unit x)
  cost i _ := used c n ((store v unit D).archive.program.size x) i
  occupied _ _ := 0
  main := ()
  raw p y := Dyadic.scaled 0 (integer v unit x p y)
  first p y := by simpa [Dyadic.scaled] using original v unit D x p y
  out p y := Dyadic.scaled 0 (Dyadic.residue 0 (2048*b.E n) (integer v unit x p y))
  stage p y := by
    rw [←digit_eq]
    rw [Rat.cast_natCast]
    exact score (save v unit x p y)
  launch p y := (Dyadic.reduce 0 (Nat.mul_pos (by decide : 0 < 2048) (b.Epos n)) _).some
  hardware := 1
  space := by simpa using h.price
  initial := by simp [used]
  bits := Nat.zero_le _
  emit i hi _ _ := ⟨(),by simp only [used,sum_range_succ,one_mul]; exact le_rfl,Nat.zero_le _,
    stage v unit h x g a rails ((store v unit D).archive.program.size x) i hi⟩
  store _ := by
    refine ⟨some (save v unit x),?_,storage h _ _,le_rfl⟩
    funext p y
    refine (original v unit D (some (save v unit x)) p y).trans ?_
    change (↑(↑(save v unit x p y).val:ℤ):ℝ) = _
    rw [Int.cast_natCast]
    exact (score _).symm

theorem sources (D : ℕ → ℕ) (align : c.A = b.A) (small : r.κ ≤ 1) (positive : 0 < c.C)
    (price : ∀ᶠ n in atTop, 2 ≤ c.hardware n) :
    ∀ᶠ n in atTop, ∀ (v : Fin (b.E n) → Euc.Space k) (unit : ∀ j, ‖v j‖ = 1) j,
      (store v unit D).Sources c g j C L H m := by
  filter_upwards [room (k:=k) c align small positive price] with n w v unit j
  exact fun ready rails x _ _ _ => ⟨machine v unit (h:=w) x g ready rails C L H m D⟩

end AtgCheck.Feedback.Bridge.Platform.Rig
