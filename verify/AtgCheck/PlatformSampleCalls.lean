import AtgCheck.PlatformSampled

/-! The same stored state has a launch, a physical invocation at every
enabled height, and an installation. This construction starts with a
stored table. It does not turn the boot network into such a table. -/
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
  (unit : ∀ j, ‖v j‖ = 1) {r : Rate} {c : Config r} (s : Samples n)

def bit (p : (board b n v unit).Input) (_ : Point (b.E n)) (_ : Unit) : ℤ :=
  if p.2.2 = (fun _ => false) then (s.2 (p.2.1 ∘ s.1)).toNat else 0

theorem binary (p y i) : bit v unit s p y i = 0 ∨ bit v unit s p y i = 1 := by
  unfold bit
  split
  · cases s.2 (p.2.1 ∘ s.1) <;> simp
  · exact Or.inl rfl

theorem eval (D : ℕ → ℕ) (p y) :
    (sampled v unit D).archive.program.value (some s) p y = (bit v unit s p y ():ℝ) :=
  value (2*b.E n+digits b n) (V n) (D n) (fun p y => bit v unit s p y ()) p y

theorem stable (p y) :
    Dyadic.residue 0 (2048*b.E n) (bit v unit s p y ()) = bit v unit s p y () := by
  have big : (1:ℤ) < 2^(0+2*(2048*b.E n)) := one_lt_pow₀ (by decide)
    (by have := b.Epos n; omega)
  unfold Dyadic.residue
  have := binary v unit s p y ()
  exact Int.emod_eq_of_lt (by omega) (by omega)

variable (w : Room b c k n) (g : Geometry) (a : c.Valid n) (rails : Rails c.A n (b.E n))
include w in
theorem call (Y i : ℕ) (hi : i < a.schedule.J) :
    Nonempty (TagRoute.Call.Protocol.Invocation k (a.schedule.g i)
      (width r.κ (a.schedule.g i)) (TagRoute.Call.Center.frame v).layout g
      (c.params rails Y (Nat.cast_nonneg _)) i
      (TagRoute.Call.Center.signal (par:=c.params rails Y (Nat.cast_nonneg _)) (bit v unit s))
      (TagRoute.Call.Center.signal (par:=c.params rails Y (Nat.cast_nonneg _)) (bit v unit s))) := by
  obtain ⟨lo,fee,t,low,high⟩ := jobs a w.wide w.small rails Y hi
  let p := c.params rails Y (Nat.cast_nonneg _)
  have z := (p.pos.trans_le p.floor).trans_le (volume.lower p.base i)
  have cap : 2^(2*b.E n)*Fintype.card Unit ≤ 2^(p.C*volume p.base i) := by
    rw [Fintype.card_unit,mul_one]
    apply Nat.pow_le_pow_right (by decide)
    exact (Nat.le_add_right _ _).trans (((fits w Y).trans (volume.lower ..)).trans
      (Nat.le_mul_of_pos_left _ w.positive))
  have tiny (p y i) : Coeff 0 (bit v unit s p y i) := by
    rcases binary v unit s p y i with eq | eq
    · rw [eq,Int.cast_zero]; exact Coeff.zero
    · rw [eq,Int.cast_one]; exact Coeff.one
  exact ⟨invoke (par:=p) (i:=i) v g (bit v unit s) tiny cap unit (Fin t)
    (z.trans_le low) lo fee (by rw [Fintype.card_fin]) low high⟩

variable {W l : ℕ} [NeZero k] [NeZero l] {P : Params} {K : Kit P k W l}
  (C : ClockFor K) (L H m : ℕ)

def localMachine (D : ℕ → ℕ) :
    Machine (sampled v unit D) c g a rails (some s) C L H m where
  State _ := Unit
  value _ _ := TagRoute.Call.Center.signal (par:=c.params rails 0 le_rfl) (bit v unit s)
  cost i _ := used c n (2*b.E n+digits b n) i
  occupied _ _ := 0
  main := ()
  raw p y := Dyadic.scaled 0 (bit v unit s p y ())
  first p y := by simpa [Dyadic.scaled] using eval v unit s D p y
  out p y := Dyadic.scaled 0 (Dyadic.residue 0 (2048*b.E n) (bit v unit s p y ()))
  stage p y := by
    erw [stable v unit s p y]
    change (∑ i, (bit v unit s p y i:ℝ)) = _
    simp [Dyadic.scaled]
  launch p y := (Dyadic.reduce 0 (Nat.mul_pos (by decide : 0 < 2048) (b.Epos n)) _).some
  hardware := 1
  space := by simpa using w.price
  initial := by simp only [used,zero_add,sum_range_one,one_mul]; exact le_rfl
  bits := Nat.zero_le _
  emit i hi _ _ := ⟨(),by simp only [used,sum_range_succ,one_mul]; exact le_rfl,Nat.zero_le _,
    call v unit s w g a rails (2*b.E n + digits b n) i hi⟩
  store _ := by
    refine ⟨some s,?_,storage w _ _,le_rfl⟩
    funext p y
    simpa [TagRoute.Call.Center.signal] using eval v unit s D p y

theorem together {D : ℕ → ℕ} (align : c.A = b.A) (margin : r.ε < c.A)
    (small : r.κ ≤ 1) (positive : 0 < c.C) (price : ∀ᶠ n in atTop, 2 ≤ c.hardware n)
    (slow : Slow J (fun n => D n)) (z : ℕ) :
    ∀ᶠ n in atTop, ∀ (v : Fin (b.E n) → Euc.Space k) (unit : ∀ j, ‖v j‖ = 1) j,
      (sampled v unit D).Install c j z ∧
        ∀ s, (sampled v unit D).Fits c j z (some s) ∧
          ∀ (a : c.Valid n) (rails : Rails c.A n (b.E n)),
            Nonempty (Machine (sampled v unit D) c g a rails (some s) C L H m) := by
  filter_upwards [installation (k:=k) (b:=b) (c:=c) align margin slow z,
    room (k:=k) c align small positive price] with n installed r v unit j
  obtain ⟨target,admit⟩ := installed v unit j
  exact ⟨target,fun s => ⟨admit s,fun a rails =>
    ⟨localMachine v unit s r g a rails C L H m D⟩⟩⟩

end AtgCheck.Feedback.Bridge.Platform.Rig
