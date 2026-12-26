import AtgCheck.ProbeModel

/-! The liminf inequality of Theorem 12.1. The initial grid restriction is unnecessary for the inequality. The same proof works for every point in the box with the same marking order. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

variable {N l : ℕ} {P : Params} {n : ℕ → ℕ}
  [NeZero k] [NeZero l] [NeZero N] [∀ g, NeZero (n g)]
  {A : (g : ℕ) → Layout P.M (n g) N k l}
  {x y : (g : ℕ) → Distances (n g) N k}

structure Groups (P : Params) {n : ℕ → ℕ} {N k l : ℕ} [NeZero l]
    (A : (g : ℕ) → Layout P.M (n g) N k l) (C : ℝ) : Prop where
  positive : 0 < C
  capacity : ∀ᶠ g in atTop, (∑ j, ((A g).board.size j:ℝ)) ≤ C*n g*N
  thresholds : ∀ᶠ g in atTop, ∀ j, (A g).board.a j = ⌈P.fraction k l C * (A g).board.size j⌉₊
  large : ∀ b : ℝ, ∀ᶠ g in atTop, ∀ j, b ≤ ((A g).board.size j:ℝ)

omit [NeZero N] [∀ g, NeZero (n g)] in
theorem Groups.spare (h : Groups P A c) : ∀ᶠ g in atTop, P.Spare l (A g).board k := by
  have p := Params.fraction_pos (P:=P) (k:=k) (l:=l) h.positive
  filter_upwards [h.capacity,h.thresholds,h.large (1/P.fraction k l c)] with g a b u
  exact Params.spare h.positive a b (fun j => by rw [mul_comm];exact (div_le_iff₀ p).mp (u j))

omit [NeZero k] [NeZero N] in
lemma lower_excess {m : ℕ} (x : Distances m N k) (s : ℝ) :
    -P.j s ≤ P.excess s x := by
  have h : 0 ≤ P.f x := Family.value_nn ..
  unfold Params.excess
  split
  · exact le_max_of_le_left (by linarith)
  · linarith

variable [Laws]

theorem activation_bound (r : P.Ready k N l δ) (g : Groups P A c)
    (hs : 0 < s) (unit : s ≤ 1)
    (box : ∀ᶠ i in atTop, P.Box (x i)) (box' : ∀ᶠ i in atTop, P.Box (y i))
    (core : Tendsto (fun i => (A i).discrepancy (x i)) atTop (𝓝 0))
    (excess : 0 < liminf (fun i => P.excess s (x i)) atTop)
    (post : Tendsto (fun i => (A i).after s (x i) (y i)) atTop (𝓝 0)) :
    P.fee * P.density k N l/2 ≤ liminf (fun i => (A i).net s (x i) (y i)) atTop := by
  apply le_liminf_of_le
  · refine IsBoundedUnder.isCoboundedUnder_ge (isBoundedUnder_of_eventually_le
      (a:=(P.c+P.B N)*P.base k N) ?_)
    filter_upwards [box,box'] with i a b
    exact (A i).net_upper unit a b
  have e := eventually_lt_of_lt_liminf excess (isBoundedUnder_of_eventually_ge
    (a:= -P.j s) (Eventually.of_forall fun i => lower_excess (x i) s))
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have a := r.pos
  have b := Params.density_pos (P:=P) (k:=k) (N:=N) (l:=l)
  filter_upwards [box,g.spare,e,core.eventually_le_const (show 0 < δ/(2*N) by positivity),
    post.eventually_le_const (show 0 < P.density k N l*δ/4 by positivity)] with i h f v d q
  exact (A i).force r f hs unit h v d q

theorem activation (r : P.Ready k N l δ) (g : Groups P A c)
    (hs : 0 < s) (unit : s ≤ 1)
    (box : ∀ᶠ i in atTop, P.Box (x i)) (box' : ∀ᶠ i in atTop, P.Box (y i))
    (core : Tendsto (fun i => (A i).discrepancy (x i)) atTop (𝓝 0))
    (excess : 0 < liminf (fun i => P.excess s (x i)) atTop)
    (post : Tendsto (fun i => (A i).after s (x i) (y i)) atTop (𝓝 0)) :
    0 < liminf (fun i => (A i).net s (x i) (y i)) atTop :=
  (half_pos (mul_pos P.fee_pos Params.density_pos)).trans_le
    (activation_bound r g hs unit box box' core excess post)

end AtgCheck.Probe
