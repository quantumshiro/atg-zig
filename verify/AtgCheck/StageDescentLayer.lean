import AtgCheck.StageDescentChange

noncomputable section
namespace AtgCheck.StageDescent
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Finset Filter
open scoped Classical Topology

/-! One §13 substitution inside the current signed path sum.
Old assignments are regrouped by their original descriptors. The
price is charged once per old/new descriptor pair, never per path. -/

structure Layer (X : Type) (w : Window) where
  Path : Type
  Desc : Type
  Setting : Type
  [paths : Fintype Path]
  [descriptors : Fintype Desc]
  [settings : Fintype Setting]
  owner : Path → Desc
  exponent : Desc → ℤ
  increment : Desc → Setting → ℤ
  discard : Desc → Setting → Bool
  old : Path → X → ℝ
  output : Path → Setting → X → ℝ
  count : Fintype.card Path ≤ 2^w.bits
  integral (i x) : Grid 2 0 (old i x)
  unit (i x) : ‖old i x‖ ≤ 1
  after (i z x) : Grid 2 0 (output i z x)
  routing (i x) : Close (w.c*w.U) (w.c*w.U) (old i x)
    (∑ z, (2:ℝ)^(increment (owner i) z) * output i z x)

attribute [instance] Layer.paths Layer.descriptors Layer.settings

namespace Window

def budget (w : Window) (a : ℕ) := w.high + (w.C+2)*w.W + a

lemma range (w : Window) {j d : ℤ} {a : ℕ}
    (h : w.retain j) (le : |d| ≤ a) :
    |j+d| ≤ (w.budget a:ℤ) := by
  unfold retain low at h
  unfold budget
  have := abs_le.mp le
  exact abs_le.mpr (by omega)

end Window

namespace Layer
variable {X : Type} {w : Window} (s : Layer X w)

def input (x : X) := ∑ i, (2:ℝ)^(s.exponent (s.owner i)) * s.old i x

def group (d : s.Desc) (z : s.Setting) (x : X) :=
  ∑ i ∈ univ.filter (s.owner · = d), s.output i z x

def present (d : s.Desc) := w.retain (s.exponent d)

def piece (d : s.Desc) (z : s.Setting) : X → ℝ :=
  if s.present d then ((2:ℝ)^(s.exponent d + s.increment d z)) • s.group d z else 0

def next (x : X) := ∑ d, ∑ z, if s.discard d z then 0 else s.piece d z x

def waste (k : s.Desc × s.Setting) : X → ℝ :=
  if s.discard k.1 k.2 then s.piece k.1 k.2 else 0

def replacement (i : s.Path) (x : X) :=
  if s.present (s.owner i) then
    (2:ℝ)^s.exponent (s.owner i) *
      ∑ z, (2:ℝ)^s.increment (s.owner i) z * s.output i z x
  else 0

lemma grouped (x : X) : (∑ i, s.replacement i x) = ∑ d, ∑ z, s.piece d z x := by
  rw [← sum_fiberwise univ s.owner (fun i => s.replacement i x)]
  refine sum_congr rfl fun d _ => ?_
  have eq (i : s.Path) (hi : i ∈ univ.filter (s.owner · = d)) :
      s.replacement i x = if s.present d then
        (2:ℝ)^(s.exponent d) * ∑ z, (2:ℝ)^(s.increment d z) * s.output i z x else 0 := by
    rw [replacement,(mem_filter.mp hi).2]
  rw [sum_congr rfl eq]
  by_cases h : s.present d
  · simp only [piece,if_pos h,Pi.smul_apply,smul_eq_mul,group,mul_sum,
      zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),mul_assoc]
    rw [sum_comm]
  simp [piece,h]

lemma identity (x : X) :
    (∑ i, s.replacement i x) = s.next x + ∑ k, s.waste k x := by
  rw [grouped,next,Fintype.sum_prod_type,← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : s.discard d z <;> simp [waste,h]

lemma local_close (x : X) :
    Close w.high w.high (s.input x) (s.next x + ∑ k, s.waste k x) := by
  rw [← identity,input]
  exact Close.total s.count fun i =>
    w.local_error (s.integral i x) (s.unit i x) (s.routing i x) (s.exponent (s.owner i))

variable {a : ℕ} {P : Price X} {width r : ℝ}

theorem denominator (bound : ∀ d z, |s.increment d z| ≤ (a:ℤ))
    (k : s.Desc × s.Setting) (x : X) :
    Grid 2 (-(w.budget a:ℤ)) (s.waste k x) := by
  rcases k with ⟨d,z⟩
  by_cases h : s.discard d z
  · by_cases e : s.present d
    · simp only [waste,if_pos h,piece,if_pos e,Pi.smul_apply,smul_eq_mul]
      have le := (abs_le.mp (w.range e (bound d z))).1
      have integral : Grid 2 0 (s.group d z x) := Grid.sum fun i _ => s.after i z x
      have scalar : Grid 2 (s.exponent d + s.increment d z)
          ((2:ℝ)^(s.exponent d + s.increment d z)) := by
        simpa using (Grid.zpow (K:=ℝ) (d:=2) (a:=s.exponent d + s.increment d z))
      exact (scalar.mul integral Rail.radix).weaken Rail.radix (by omega)
    simpa [waste,h,piece,e] using (Grid.zero (K:=ℝ) (d:=2) (a:=-(w.budget a:ℤ)))
  simpa [waste,h] using (Grid.zero (K:=ℝ) (d:=2) (a:=-(w.budget a:ℤ)))

/-- Discarded groups consume the uniform price budget. Retained groups
become the next stage. The precision is independent of the descriptor
and of the selected exterior pins. -/
def change (cost : Laws P width) (bound : ∀ d z, |s.increment d z| ≤ (a:ℤ))
    (paid : ∀ d z, s.present d → s.discard d z → P (s.group d z) r) :
    Change P r w.high w.high (w.budget a)
      (Fintype.card s.Desc * Fintype.card s.Setting) s.input s.next where
  Index := s.Desc × s.Setting
  term := s.waste
  count := (Fintype.card_prod ..).le
  paid k := by
    rcases k with ⟨d,z⟩
    by_cases h : s.discard d z
    · by_cases e : s.present d
      · simpa [waste,h,piece,e] using cost.scale
          ((2:ℝ)^(s.exponent d+s.increment d z)) (paid d z e h)
      simpa [waste,h,piece,e] using cost.zero r
    simpa [waste,h] using cost.zero r
  grid := s.denominator bound
  approx := s.local_close

end Layer
end AtgCheck.StageDescent
