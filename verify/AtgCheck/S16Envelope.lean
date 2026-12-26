import AtgCheck.S16Tiny

/-! Uniform logarithmic envelopes. Level none means log⁺ ≤ poly.
Level some d allows the additional factor 2^(J^d). In particular d
can be fixed before choosing the power t. -/
noncomputable section
namespace AtgCheck.Transfer.Growth
open Filter
open scoped Classical Topology

variable {J : Scale} {f g u v : ℕ → ℝ}

def amplifier (J : Scale) (d : Option ℕ) (i : ℕ) :=
  match d with
  | none => (1:ℝ)
  | some k => (2:ℝ)^((J i)^k)

theorem one_amp (J : Scale) (d : Option ℕ) (i : ℕ) : 1 ≤ amplifier J d i := by
  cases d with
  | none => exact le_rfl
  | some k => exact one_le_pow₀ (by norm_num)

def Envelope (J : Scale) (d : Option ℕ) (f : ℕ → ℝ) :=
  ∃ u, Poly J u ∧ ∀ᶠ i in atTop, |f i| ≤ (2:ℝ)^(u i * amplifier J d i)

variable {d : Option ℕ}

theorem Poly.envelope (p : Poly J f) (d : Option ℕ) : Envelope J d f := by
  refine ⟨J.n, Poly.scale J, ?_⟩
  filter_upwards [(Super.exp J).dominates p.abs,J.large 0] with i hi hp
  apply hi.trans
  rw [←Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_mul_of_one_le_right hp (one_amp ..))

namespace Envelope

theorem const (J : Scale) (d : Option ℕ) (x : ℝ) : Envelope J d (fun _ => x) :=
  (Poly.const J x).envelope d

theorem ordinary (p : Poly J u) (h : ∀ᶠ i in atTop, |f i| ≤ (2:ℝ)^(u i)) :
    Envelope J none f := by
  refine ⟨u,p,?_⟩
  simpa [amplifier] using h

theorem exponent (p : Poly J f) : Envelope J none (fun i => (2:ℝ)^(f i)) :=
  ordinary p (Eventually.of_forall fun _ => (abs_of_pos (by positivity)).le)

theorem mono (h : Envelope J d f) (e : ∀ᶠ i in atTop, |g i| ≤ |f i|) : Envelope J d g := by
  obtain ⟨u,p,hu⟩ := h
  exact ⟨u,p,(e.and hu).mono (fun _ hi => hi.1.trans hi.2)⟩

theorem le (h : Envelope J d f) (e : ∀ᶠ i in atTop, 0 ≤ g i ∧ g i ≤ f i) : Envelope J d g := by
  apply h.mono
  filter_upwards [e] with i hi
  rw [abs_of_nonneg hi.1]
  exact hi.2.trans (le_abs_self _)

theorem promote (h : Envelope J none f) (d : Option ℕ) : Envelope J d f := by
  obtain ⟨u,p,hu⟩ := h
  refine ⟨_,p.abs,?_⟩
  filter_upwards [hu] with i hi
  apply hi.trans
  rw [amplifier,mul_one]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (one_amp ..)))

theorem mul (a : Envelope J d f) (b : Envelope J d g) :
    Envelope J d (fun i => f i * g i) := by
  obtain ⟨u,p,hu⟩ := a
  obtain ⟨v,q,hv⟩ := b
  refine ⟨_,p.add q,?_⟩
  filter_upwards [hu,hv] with i hi hj
  rw [abs_mul,add_mul,Real.rpow_add (by norm_num)]
  exact mul_le_mul hi hj (abs_nonneg _) (by positivity)

theorem add (a : Envelope J d f) (b : Envelope J d g) :
    Envelope J d (fun i => f i + g i) := by
  obtain ⟨u,p,hu⟩ := a
  obtain ⟨v,q,hv⟩ := b
  refine ⟨_,(p.abs.add q.abs).add (Poly.const J 1),?_⟩
  filter_upwards [hu,hv] with i hi hj
  have hp := one_amp J d i
  let A := (|u i| + |v i|) * amplifier J d i
  have h₁ : u i * amplifier J d i ≤ A := by
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (le_add_of_nonneg_right (abs_nonneg _))) (zero_le_one.trans hp)
  have h₂ : v i * amplifier J d i ≤ A := by
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (le_add_of_nonneg_left (abs_nonneg _))) (zero_le_one.trans hp)
  have left := hi.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) h₁)
  have right := hj.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) h₂)
  apply ((abs_add_le ..).trans (add_le_add left right)).trans
  rw [←mul_two,add_mul,one_mul,Real.rpow_add (by norm_num)]
  exact mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_one_le (by norm_num) hp) (by positivity)

theorem pow (a : Envelope J d f) {k : ℕ → ℕ} (p : Poly J (fun i => (k i:ℝ))) :
    Envelope J d (fun i => f i ^ k i) := by
  obtain ⟨u,q,h⟩ := a
  refine ⟨_,q.mul p,?_⟩
  filter_upwards [h] with i hi
  rw [abs_pow,mul_right_comm _ (k i:ℝ),Real.rpow_mul (by norm_num),Real.rpow_natCast]
  exact pow_le_pow_left₀ (abs_nonneg _) hi _

theorem small (a : Envelope J d f) (q : Super J (fun i => g i / amplifier J d i)) :
    Tiny J (fun i => f i * (2:ℝ)^(-g i)) := by
  obtain ⟨u,p,h⟩ := a
  have rem : Super J (fun i => g i - u i * amplifier J d i) := by
    intro k
    filter_upwards [q.dominates ((Poly.power J k).add p),J.large 0] with i hi hn
    have pos := one_amp J d i
    have upper := (le_div_iff₀ (zero_lt_one.trans_le pos)).mp hi
    rw [add_mul] at upper
    exact (le_mul_of_one_le_right (pow_nonneg hn k) pos).trans (le_sub_iff_add_le.mpr upper)
  apply (Tiny.exp rem).mono
  filter_upwards [h] with i hi
  rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^(-g i)),abs_of_pos (by positivity :
    0 < (2:ℝ)^(-(g i - u i * amplifier J d i))),neg_sub,sub_eq_add_neg,Real.rpow_add (by norm_num)]
  exact mul_le_mul_of_nonneg_right hi (by positivity)

theorem low (a : Envelope J none f) (q : Super J g) :
    Tiny J (fun i => f i * (2:ℝ)^(-g i)) :=
  a.small (by simpa [amplifier])

end Envelope
end AtgCheck.Transfer.Growth
