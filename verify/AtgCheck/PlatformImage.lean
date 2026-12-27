import AtgCheck.PlatformRig
import AtgCheck.PlatformRound

/-! A finite archive of coefficient functions. The size field counts
the copied exterior and the witness for one coefficient. The time to
compute the stored function is a separate issue. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Platform.Rig
open OAI.NumberTheory.Transcendence TensorRate TensorRate.Copy
open OAI.NumberTheory.HeckeWeil.Flats hiding Point
open AtgCheck.TagRoute.Call.Center
open StageDescent StageDescent.Series Finset Filter
open scoped Classical

variable {b : Budget} {n k : ℕ} (v : Fin (b.E n) → Euc.Space k)
  (unit : ∀ j, ‖v j‖ = 1)

def scalar {X A : Type} (size V D : ℕ) (f : A → X → ℤ) : Display A X V D where
  size := size
  occupied := 0
  a := {
    Desc := Unit
    bits := 0
    code := ⟨fun _ _ => false,fun _ _ _ => Subsingleton.elim ..⟩
    power _ := 0
    bound _ := by simp
    term _ p x := f p x }
  short := Nat.zero_le _
  integer _ p x := ⟨f p x,rfl⟩

theorem value {X A : Type} (size V D : ℕ) (f : A → X → ℤ) (p : A) (x : X) :
    (scalar size V D f).a.value p x = f p x := by
  change (∑ _ : Unit, (2:ℝ)^(0:ℤ)*(f p x:ℝ)) = _
  simp

def digits (b : Budget) (n : ℕ) := 2*(2048*b.E n)
abbrev Digit (b : Budget) (n : ℕ) := Fin (2^digits b n)
abbrev Image := (board b n v unit).Input → Point (b.E n) → Digit b n

def store (D : ℕ → ℕ) : Platform (Euc.Space k) b D n :=
  { base b n v unit with
    board := board b n v unit
    archive := {
      State := Image v unit
      graph z := scalar (2*b.E n + digits b n) (V n) (D n) (fun p x => (z p x).val) } }

variable {D : ℕ → ℕ}
def integer (x : Option (Image v unit)) (p : (board b n v unit).Input) (y : Point (b.E n)) : ℤ :=
  match x with
  | none => (board b n v unit).integer p y
  | some z => (z p y).val

theorem original (D : ℕ → ℕ) (x : Option (Image v unit)) (p y) :
    (store v unit D).archive.program.value x p y = integer v unit x p y := by
  cases x with
  | none =>
    exact (congrFun ((board b n v unit).original (V n) (D n) p) y).trans
      ((board b n v unit).value p y)
  | some z =>
    exact value (2*b.E n+digits b n) (V n) (D n)
      (fun p y => ((z p y).val:ℤ)) p y

def digit (b : Budget) (n : ℕ) (x : ℤ) : Digit b n :=
  ⟨(Dyadic.residue 0 (2048*b.E n) x).toNat,by
    let r := Dyadic.residue 0 (2048*b.E n) x
    have pos : 0 ≤ r := Int.emod_nonneg _ (by positivity)
    have lt : r < (2:ℤ)^digits b n := by
      unfold r Dyadic.residue digits
      rw [zero_add]
      exact Int.emod_lt_of_pos _ (by positivity)
    exact_mod_cast (show (r.toNat:ℤ) < 2^digits b n by rwa [Int.toNat_of_nonneg pos])⟩

theorem digit_eq (x : ℤ) :
    ((digit b n x).val:ℚ) = Dyadic.scaled 0 (Dyadic.residue 0 (2048*b.E n) x) := by
  have h : 0 ≤ Dyadic.residue 0 (2048*b.E n) x := Int.emod_nonneg _ (by positivity)
  simp only [digit,Dyadic.scaled,Nat.cast_zero,neg_zero,zpow_zero,one_mul]
  rw [← Int.cast_natCast,Int.toNat_of_nonneg h]

def tally (z i : Digit b n) : ℤ := if i < z then 1 else 0

theorem bound (z i : Digit b n) : Coeff 0 (tally z i) := by
  unfold tally
  split
  · rw [Int.cast_one]; exact Coeff.one
  rw [Int.cast_zero]; exact Coeff.zero

theorem score (z : Digit b n) : ∑ i, (tally z i:ℝ) = z.val := by
  simp only [tally,Int.cast_ite,Int.cast_zero,Int.cast_one,←sum_filter]
  rw [show univ.filter (fun i => i < z) = Iio z by ext; simp]
  simp

variable {r : Rate} (c : Config r)
structure Room (b : Budget) (c : Config r) (k n : ℕ) : Prop where
  wide : Wide k r.κ n
  small : r.κ ≤ 1
  positive : 0 < c.C
  price : 2 ≤ c.hardware n
  enough : 2*b.E n + digits b n ≤ e c.A n * hp (2*r.κ) n

theorem room (align : c.A = b.A) (small : r.κ ≤ 1) (positive : 0 < c.C)
    (price : ∀ᶠ n in atTop, 2 ≤ c.hardware n) :
    ∀ᶠ n in atTop, Room b c k n := by
  filter_upwards [wide k r.pos,b.eventual,price,
    (hp_top (show 0 < 2*r.κ by have := r.pos; positivity)).eventually
      (eventually_ge_atTop 4098)] with n w a p hi
  refine ⟨w,small,positive,p,?_⟩
  rw [align]
  have h := a.valid.upper
  apply le_trans _ (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
  have f : (b.E n:ℝ) ≤ e b.A n := by exact_mod_cast h
  unfold digits
  push_cast
  linarith

end AtgCheck.Feedback.Bridge.Platform.Rig
