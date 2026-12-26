import AtgCheck.ProbeGridReady

/-! The numerical replay rule. Finite metric advice only needs upper witnesses. Each root may use a different entry, and no oracle for recognizing spectral metrics is assumed. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

namespace Scope

def Witness (A : Scope I) (x : I → ℝ) (e : ℝ) :=
  ∃ p, A.ball.Pass (A.values x) p e

theorem frame (A : Scope I) (flat : Flat k) (z : A.X → Space k)
    (x : I → ℝ) (e : 0 ≤ ε)
    (demands : ∀ j, |dist (z (A.ball.pair j).1) (z (A.ball.pair j).2) - A.values x j| ≤ ε)
    (links : ∀ j, dist (z (A.ball.link j).1) (z (A.ball.link j).2) ≤ A.ball.length j+ε) :
    A.Witness x ε := by
  obtain ⟨p,t⟩ := flat
  refine ⟨p.pull z,e,fun i => ?_,fun i => ?_⟩
  · rw [Ball.span,Price.d_pull,t]
    exact demands i
  · rw [Ball.span,Price.d_pull,t]
    exact links i

theorem upper {J : Type} [Fintype J] {A : J → Scope I} {x : I → ℝ} {slack : J → ℝ}
    (w : ∀ j, (A j).Witness x (slack j)) : Survey.total A x ≤ ∑ j, slack j := by
  exact sum_le_sum (fun j _ => (A j).ball.test_le (w j).choose_spec)

end Scope

namespace Exact.Setup
local instance : Laws := Laws.hwAssembled
variable {p : Setup} [NeZero k] {l : ℕ} [NeZero l]

theorem verified (h : p.Valid) (A : Layout (p.parameters h k).M p.n p.N k l)
    (x y : p.Values k) (S : Finset (Chain (Tile p.n p.N) l))
    (r : (p.parameters h k).Ready k p.N l δ)
    (spare : (p.parameters h k).Spare l A.board k)
    (box : p.bounded x) (ex : 0 < (p.excess x).num)
    (pack : Packing (A.board.Good (p.mark x)) S)
    (before after : A.Root → ℝ)
    (pre : ∀ i, (A.core i).Witness (p.decode x) (before i))
    (post : ∀ i, (A.tested S i).Witness (p.decode y) (after i))
    (a : (∑ i, before i)/p.n ≤ δ/(2*p.N))
    (b : (∑ i, after i)/p.n ≤ (p.parameters h k).density k p.N l*δ/4) :
    0 < (p.margin S.card x y).num := by
  have pos : 0 < (p.excess x).den := by
    have d : 0 < (p.potential x).den := denom_pos h _
    have v : 0 < ((p.potential x).sub p.penalty).den := Nat.mul_pos d (penalty_den h)
    have z : 0 < (p.average x).den := Nat.mul_pos h.nonzero p.npos
    rw [excess]
    split
    · unfold Ratio.larger
      split <;> assumption
    exact v
  have hi : 0 < (p.excess x).value := div_pos (Int.cast_pos.mpr ex) (Nat.cast_pos.mpr pos)
  have w := margin_bound h A x y S r spare box hi pack
    ((div_le_div_of_nonneg_right (Scope.upper pre) (Nat.cast_nonneg _)).trans a)
    ((div_le_div_of_nonneg_right (Scope.upper post) (Nat.cast_nonneg _)).trans b)
  have t := (half_pos (mul_pos (p.parameters h k).fee_pos Params.density_pos)).trans_le w
  by_contra! z
  exact t.not_ge (div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr z) (Nat.cast_nonneg _))

end Exact.Setup

end AtgCheck.Probe
