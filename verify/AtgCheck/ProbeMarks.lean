import AtgCheck.ProbeBox
import AtgCheck.ProbePacking

/-! Deterministic marks in the Zig order (+e₁, −e₁, …). A heavy array has at least T² nN/(4k) marked tiles. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

variable {n N l : ℕ}

def axes (k : ℕ) : List (Axis k) :=
  (List.finRange k).flatMap fun j => [(false,j),(true,j)]

lemma listed (u : Axis k) : u ∈ axes k := by
  obtain ⟨b,j⟩ := u
  cases b <;> simp [axes]

namespace Params
variable (P : Params) (s : ℝ) (x : Distances n N k) (i : Tile n N) (u : Axis k)

def Eligible := P.T^2 ≤ 4*k*s*P.v x i u^2

def mark := (axes k).find? (fun u => decide (P.Eligible s x i u))

lemma mark_some (h : P.mark s x i = some u) : P.Eligible s x i u :=
  of_decide_eq_true (List.find?_some (p:=fun u => decide (P.Eligible s x i u)) (l:=axes k) h)

lemma mark_none (h : P.mark s x i = none) : ¬ P.Eligible s x i u :=
  fun e => List.find?_eq_none.mp h u (listed u) (decide_eq_true e)

lemma mark_iff [NeZero k] : P.Eligible s x i u ↔
    1/(4*k:ℝ) ≤ s*(P.v x i u/P.T)^2 := by
  have t := P.T_pos
  have n : 0 < (k:ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  unfold Eligible
  rw [div_pow]
  field_simp

variable {P s x i u}

lemma Eligible.large [NeZero k] (e : P.Eligible s x i u) (unit : s ≤ 1) :
    2*P.threshold k ≤ P.v x i u := by
  have m : 0 < (k:ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have z := Real.sqrt_pos.mpr m
  have v := P.v_nn x i u
  apply le_of_sq_le_sq _ v
  rw [threshold,mul_pow,div_pow,mul_pow,Real.sq_sqrt m.le]
  unfold Eligible at e
  field_simp
  nlinarith only [e,mul_le_of_le_one_left
    (show 0 ≤ 4*(k:ℝ)*P.v x i u^2 by positivity) unit]

lemma unmarked [NeZero k] (h : P.mark s x i = none) :
    s*(∑ u, P.v x i u^2) ≤ P.T^2/2 := by
  have m : 0 < (k:ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  apply le_of_mul_le_mul_left _ (show 0 < 4*(k:ℝ) by positivity)
  rw [← mul_assoc,mul_sum]
  refine (sum_le_card_nsmul _ _ (P.T^2) (fun u _ =>
    (lt_of_not_ge (P.mark_none s x i u h)).le)).trans ?_
  simp [Axis,nsmul_eq_mul]
  linarith

lemma tally [NeZero k] (h : P.Box x) (unit : s ≤ 1) :
    s*P.sum_sq x ≤ n*N*(P.T^2/2) + ((marked (P.mark s x)).card:ℝ)*(2*k) := by
  have t (i : Tile n N) :
      s*(∑ u, P.v x i u^2) ≤ P.T^2/2 +
        (if P.mark s x i ≠ none then 2*(k:ℝ) else 0) := by
    split
    next =>
      refine (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) unit).trans ?_
      exact (h.tile_le i).trans (le_add_of_nonneg_left (by positivity))
    next g => simpa using unmarked (not_not.mp g)
  rw [sum_sq,mul_sum]
  refine (sum_le_sum (s:=univ) (fun i _ => t i)).trans_eq ?_
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul]
  simp [Tile,marked]

theorem Heavy.count [NeZero k] (high : P.Heavy s x) (h : P.Box x) (unit : s ≤ 1) :
    P.T^2*n*N ≤ 4*k*((marked (P.mark s x)).card:ℝ) := by
  unfold Heavy at high
  linarith [tally h unit]

end Params

end AtgCheck.Probe
