import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The quantifiers used in §16. The scale may tend to infinity along
an arbitrary sequence. Polynomial exponents are fixed natural numbers. -/
noncomputable section
namespace AtgCheck.Transfer.Growth
open Filter
open scoped Classical Topology

structure Scale where
  level : ℕ → ℕ
  tends : Tendsto level atTop atTop

instance : CoeFun Scale (fun _ => ℕ → ℕ) := ⟨Scale.level⟩

def Scale.n (J : Scale) (i : ℕ) : ℝ := J i

theorem Scale.large (J : Scale) (c : ℝ) : ∀ᶠ i in atTop, c ≤ J.n i :=
  ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp J.tends).eventually (eventually_ge_atTop c)

def Poly (J : Scale) (f : ℕ → ℝ) := ∃ d : ℕ, ∀ᶠ i in atTop, |f i| ≤ J.n i ^ d

def Super (J : Scale) (f : ℕ → ℝ) :=
  ∀ d : ℕ, ∀ᶠ i in atTop, J.n i ^ d ≤ f i

def Tiny (J : Scale) (f : ℕ → ℝ) :=
  ∀ u, Poly J u → ∀ᶠ i in atTop, |u i| * |f i| ≤ 1

variable {J : Scale} {f g u v : ℕ → ℝ}

namespace Poly

theorem const (J : Scale) (x : ℝ) : Poly J (fun _ => x) :=
  ⟨1,by simpa using J.large |x|⟩

theorem power (J : Scale) (d : ℕ) : Poly J (fun i => J.n i ^ d) := by
  refine ⟨d,?_⟩
  filter_upwards [J.large 0] with i hi
  exact (abs_of_nonneg (pow_nonneg hi d)).le

theorem scale (J : Scale) : Poly J J.n := by simpa using power J 1

theorem mono (h : Poly J f) (e : ∀ᶠ i in atTop, |g i| ≤ |f i|) : Poly J g := by
  obtain ⟨d,hd⟩ := h
  exact ⟨d, (e.and hd).mono fun _ a => a.1.trans a.2⟩

theorem le (h : Poly J f) (e : ∀ᶠ i in atTop, 0 ≤ g i ∧ g i ≤ f i) : Poly J g := by
  apply h.mono
  filter_upwards [e] with i hi
  rw [abs_of_nonneg hi.1]
  exact hi.2.trans (le_abs_self _)

theorem mul (h : Poly J f) (k : Poly J g) : Poly J (fun i => f i * g i) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  refine ⟨a+b,?_⟩
  filter_upwards [ha,hb] with i hi hj
  rw [abs_mul,pow_add]
  exact mul_le_mul hi hj (abs_nonneg _) ((abs_nonneg _).trans hi)

theorem add (h : Poly J f) (k : Poly J g) : Poly J (fun i => f i + g i) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  refine ⟨max a b+1,?_⟩
  filter_upwards [ha,hb,J.large 2] with i hi hj ht
  have p : 1 ≤ J.n i := by linarith
  have h₁ := hi.trans (pow_le_pow_right₀ p (le_max_left a b))
  have h₂ := hj.trans (pow_le_pow_right₀ p (le_max_right a b))
  rw [pow_succ]
  apply (abs_add_le ..).trans
  exact (add_le_add h₁ h₂).trans (by rw [←mul_two];gcongr)

theorem neg (h : Poly J f) : Poly J (fun i => -(f i)) := by
  simpa using (const J (-1)).mul h

theorem sub (h : Poly J f) (k : Poly J g) : Poly J (fun i => f i - g i) :=
  by simpa [sub_eq_add_neg] using h.add k.neg

theorem pow (h : Poly J f) (k : ℕ) : Poly J (fun i => f i ^ k) := by
  induction k with
  | zero => simpa using const J 1
  | succ k ih => simpa only [pow_succ] using ih.mul h

theorem abs (h : Poly J f) : Poly J (fun i => |f i|) := by
  exact h.mono (Eventually.of_forall fun i => (abs_abs _).le)

end Poly

namespace Super

theorem dominates (h : Super J f) (p : Poly J g) : ∀ᶠ i in atTop, g i ≤ f i := by
  obtain ⟨d,hd⟩ := p
  filter_upwards [hd,h d] with i hi hj
  exact (le_abs_self _).trans (hi.trans hj)

theorem atTop (h : Super J f) : Tendsto f Filter.atTop Filter.atTop :=
  tendsto_atTop.2 (fun c => h.dominates (Poly.const J c))

theorem mono (h : Super J f) (e : ∀ᶠ i in Filter.atTop, f i ≤ g i) : Super J g :=
  fun d => ((h d).and e).mono fun _ hi => hi.1.trans hi.2

theorem sub (h : Super J f) (p : Poly J g) : Super J (fun i => f i-g i) := by
  intro d
  filter_upwards [h.dominates ((Poly.power J d).add p)] with i hi
  exact le_sub_iff_add_le.mpr hi

theorem div (h : Super J f) (p : Poly J g) (hg : ∀ᶠ i in Filter.atTop, 0 < g i) :
    Super J (fun i => f i/g i) := by
  intro d
  filter_upwards [h.dominates ((Poly.power J d).mul p),hg] with i hi hp
  exact (le_div_iff₀ hp).mpr hi

theorem half (h : Super J f) : Super J (fun i => f i/2) :=
  h.div (Poly.const J 2) (Eventually.of_forall fun _ => by norm_num)

theorem exp (J : Scale) : Super J (fun i => (2:ℝ)^(J i)) := by
  intro d
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1:ℝ) < 2)).comp J.tends
  filter_upwards [lim.eventually_le_const zero_lt_one] with i hi
  exact (div_le_one (by positivity : 0 < (2:ℝ)^(J i))).mp hi

end Super
end AtgCheck.Transfer.Growth
