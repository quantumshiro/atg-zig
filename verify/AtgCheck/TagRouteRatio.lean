import AtgCheck.TagRouteDeficit

/-! The maximum price per tick is attained. Normalization makes it positive on a connected nonsingleton ball, including repeated edges or pairs of zero assigned length. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Motif
local instance : Laws := Laws.hwAssembled
variable {D E : Type} {B : Ball X D E} {x y : D → ℝ} {h q : ℕ}

namespace Picture
variable [Fintype D] {T : Picture D E} {p : Price ℚ X}

lemma Failed.mass (f : T.Failed B h) : 2 < T.mass := by
  obtain ⟨p,_⟩ := Laws.plane ℚ
  let z := p.pull (fun _ : X => 0)
  have e : T.tight B z := by
    intro i
    simp only [z,Ball.span,Price.d_pull,d_self]
    exact Nat.cast_nonneg _
  have u : 0 < (T.mass:ℝ)-2 := by
    simpa only [Ball.span,z,Price.d_pull,d_self,sum_const_zero] using gap f e
  exact_mod_cast (sub_pos.mp u)

lemma Failed.nonempty (f : T.Failed B h) : Nonempty D := by
  by_contra! g
  have a := f.mass
  simp [Picture.mass] at a

def rate (T : Picture D E) (B : Ball X D E) (p : Price ℚ X) (e : D ⊕ E) :=
  Ball.span p (pair B e) / T.cap e

def Best (T : Picture D E) (B : Ball X D E) (p : Price ℚ X) (e : D ⊕ E) :=
  ∀ i, T.rate B p i ≤ T.rate B p e

lemma Failed.best [Fintype E] (f : T.Failed B h) (p : Price ℚ X) :
    ∃ e, T.Best B p e := by
  let : Nonempty D := f.nonempty
  obtain ⟨e,_,a⟩ := exists_max_image univ (T.rate B p) univ_nonempty
  exact ⟨e,fun i => a i (mem_univ _)⟩

variable {e : D ⊕ E}

omit [Fintype D] in
lemma Best.cap (a : T.Best B p e) (i : D ⊕ E) :
    Ball.span p (pair B i) ≤ T.rate B p e * T.cap i :=
  (div_le_iff₀ (Nat.cast_pos.mpr (T.cap_pos i))).mp (a i)

omit [Fintype D] in
lemma zero_distance (l : ∀ i, Ball.span p (B.link i) ≤ 0) (u v : X) :
    p.d u v ≤ 0 := by
  induction B.connected u v with
  | refl => exact (d_self _ _).le
  | @tail v w h edge ih =>
    obtain ⟨i,a⟩ := edge
    have b := l i
    rcases a with a|a <;> rw [a] at b
    · exact (d_tri _ u v w).trans (add_nonpos ih b)
    rw [Ball.span,d_comm] at b
    exact (d_tri _ u v w).trans (add_nonpos ih b)

omit [Fintype D] in
lemma Best.positive [Fintype X] [Nonempty X] (a : T.Best B p e)
    (normalized : p.width id = 1) : 0 < T.rate B p e := by
  by_contra! v
  have z (i : E) : Ball.span p (B.link i) ≤ 0 := (a.cap (.inr i)).trans
    (mul_nonpos_of_nonpos_of_nonneg v (Nat.cast_nonneg _))
  obtain ⟨x⟩ := ‹Nonempty X›
  have d := (p.width_star id x).trans (sum_nonpos fun i _ => zero_distance z x i)
  rw [normalized] at d
  exact one_pos.not_ge d

theorem Best.bound [Fintype X] [Nonempty X] (a : T.Best B p e) (f : T.Failed B h)
    (normalized : p.width id = 1) :
    (∑ i, Ball.span p (B.pair i)) < (T.mass-2)*T.rate B p e := by
  have r := a.positive normalized
  let u := p.scale (1/T.rate B p e) (by positivity)
  have b : T.tight B u := by
    intro i
    change 1/T.rate B p e*Ball.span p (pair B i) ≤ _
    rw [one_div,inv_mul_eq_div,div_le_iff₀ r,mul_comm]
    exact a.cap i
  have g := gap f b
  simp only [Ball.span,u,Price.d_scale,← mul_sum] at g
  rw [one_div,inv_mul_eq_div,div_lt_iff₀ r] at g
  exact g

end Picture
end Motif

end AtgCheck.TagRoute
