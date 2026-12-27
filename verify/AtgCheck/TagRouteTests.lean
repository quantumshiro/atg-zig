import AtgCheck.TagRouteRestoration

/-! Threshold tests on grid tables. Mean discrepancy and both excess branches have uniform perturbation bounds as the grid spacing tends to zero. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

variable {P : Params} {x y z u v : Distances n N k} {H : ℝ}

open AtgCheck.Probe.Family

namespace Tests
variable {w m g L : ℕ} {R σ : ℝ}

local instance : Laws := Laws.hwAssembled

lemma test_shift (A : Scope I) {x y : I → ℝ} (e : 0 ≤ ε)
    (h : ∀ i, |x i-y i| ≤ ε) :
    |A.test x - A.test y| ≤ ε := by
  apply A.ball.variation e
  intro i
  rw [Scope.values,Scope.values]
  cases A.key i with
  | inl v => exact h v
  | inr c => simpa using e

lemma total_shift [Fintype J] (A : J → Scope I) {x y : I → ℝ} (e : 0 ≤ ε)
    (h : ∀ i, |x i-y i| ≤ ε) (count : (Fintype.card J:ℝ) ≤ n*R) :
    Survey.total A x ≤ Survey.total A y + n*R*ε := by
  have d := sum_le_card_nsmul (univ : Finset J)
    (fun j => (A j).test x-(A j).test y) ε fun j _ =>
      (le_abs_self _).trans (test_shift (A j) e h)
  rw [sum_sub_distrib,card_univ,nsmul_eq_mul] at d
  rw [Survey.total,Survey.total]
  linarith only [d,mul_le_mul_of_nonneg_right count e]

lemma pass [Fintype J] [NeZero n] (A : J → Scope I) {q : I → Atom} {x : I → ℝ}
    (count : (Fintype.card J:ℝ) ≤ n*R)
    (hx : Family.Box q x) (hg : 0 < g) (acc : R*(1/(g:ℝ)^2) ≤ ε)
    (h : Survey.total A (Mesh.round g x) ≤ a*n) :
    Survey.total A x/n ≤ a+ε := by
  have d := total_shift A (by positivity) (Mesh.accuracy hx hg) count
  rw [div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos n))]
  linarith only [d,h,mul_le_mul_of_nonneg_left acc (Nat.cast_nonneg n)]

lemma low [NeZero N] (reg : Box.Regular (P.atom : Item n N k → Atom) n H)
    (hx : P.Box x) (hg : 0 < g) (acc : H^3*(1/(g:ℝ)^2) ≤ 1/4)
    (h : P.excess s (Mesh.round g x) ≤ 1/4) : P.excess s x ≤ 1/2 := by
  have a := reg.cost_swap hx (by positivity) (Mesh.accuracy hx hg)
  change P.f x ≤ P.f (Mesh.round g x) + _ at a
  rw [Params.excess] at h ⊢
  split_ifs at * with j
  · obtain ⟨e,d⟩ := max_le_iff.mp h
    apply max_le (by linarith)
    have q := reg.inner (z:=x-Mesh.round g x)
      (x:=injectData) (show Family.Box P.atom (injectData : Distances n N k) from ?_)
      (by positivity) (Mesh.accuracy hx hg)
    · rw [sub_inner,swap_inner,swap_inner _ (Mesh.round g x),
        mean_eq,mean_eq] at q
      have p := pow_le_pow_right₀ reg.one (show 2 ≤ 3 by norm_num)
      linarith [(abs_le.mp q).2,mul_le_mul_of_nonneg_right p
        (show 0 ≤ 1/(g:ℝ)^2 by positivity)]
    · rintro (_|_)
      · exact ⟨zero_le_one,Nat.one_le_cast.mpr (NeZero.pos N)⟩
      · exact ⟨le_rfl,(P.atom _).length⟩
  linarith

end Tests

end AtgCheck.TagRoute
