import AtgCheck.HighGrid

/-! Checking the smoothing rule without a distance matrix. The exponent
b(v) encodes R/t(v). A tight neighbor explains a propagated reduction. -/
noncomputable section
namespace AtgCheck.Repack
open Finset
open scoped BigOperators Classical
variable {V : Type}

structure Network (V : Type) where
  d : ℕ
  e : V × Fin d ≃ V × Fin d
  l : ℕ
  scale : 2^l = 4*d

namespace Network
variable (N : Network V)

def near (v w : V) := (∃ i, (N.e (v,i)).1=w) ∨ (∃ i, (N.e.symm (v,i)).1=w)

lemma positive : 0<N.d := by
  have := N.scale
  have : 0<2^N.l := by positivity
  omega

lemma steps : 0<N.l := by
  have u := N.scale
  by_contra! q
  rw [show N.l = 0 by omega,pow_zero] at u
  omega

lemma swap {v w : V} (h : N.near v w) : N.near w v := by
  rcases h with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact Or.inr ⟨(N.e (v,i)).2,by simp⟩
  · exact Or.inl ⟨(N.e.symm (v,i)).2,by simp⟩

structure Feasible (r : ℕ) (x : ℝ) (a : V → ℝ) (b : V → ℕ) : Prop where
  cap : ∀ v, b v ≤ r
  price : ∀ v, a v ≤ 2^(b v)*x
  slope : ∀ v w, N.near v w → b w ≤ b v + N.l

def Tight (x : ℝ) (a : V → ℝ) (b : V → ℕ) :=
  ∀ v, b v = 0 ∨ 2^(b v - 1)*x < a v ∨ ∃ w, N.near v w ∧ b w = b v + N.l

variable {N} {r : ℕ} {a : V → ℝ} {x : ℝ} {b c : V → ℕ}

theorem least (hx : 0≤x) (h : N.Feasible r x a b) (t : N.Tight x a b)
    (hc : N.Feasible r x a c) (v : V) : b v ≤ c v := by
  suffices aux : ∀ n u, r-b u ≤ n → b u ≤ c u by exact aux _ v le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hu
    rcases t u with z|q|⟨w,near,e⟩
    · omega
    · by_contra! bad
      exact q.not_ge ((hc.price u).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (show c u ≤ b u-1 by omega)) hx))
    · have sm : r-b w<n := by
        have := h.cap w
        have := N.steps
        omega
      have := ih (r-b w) sm w le_rfl
      have := hc.slope u w near
      omega

theorem unique (hx : 0≤x) (h : N.Feasible r x a b) (t : N.Tight x a b)
    (h' : N.Feasible r x a c) (t' : N.Tight x a c) : b=c :=
  funext fun v => le_antisymm (least hx h t h' v) (least hx h' t' h v)

end Network
end AtgCheck.Repack
