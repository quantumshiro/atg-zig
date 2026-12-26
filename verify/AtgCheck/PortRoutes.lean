import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Defs

/-! A finite route certificate for the port comparison of §10.
Every index e is a directed edge, including parallel edges. -/
noncomputable section
namespace AtgCheck.Ports
open Finset OAI.NumberTheory.Transcendence.Tensor.WireGeometry
open scoped Classical

variable {V E : Type}

structure Routes (V E : Type) where
  len : ℕ
  src : E → V
  dst : E → V
  path : V × V → ℕ → V
  step : V × V → ℕ → Option E
  first (p) : path p 0 = p.1
  last (p) : path p len = p.2
  valid (p i) : i < len →
    match step p i with
    | none => path p i = path p (i+1)
    | some e => path p i = src e ∧ path p (i+1) = dst e

namespace Routes
variable (r : Routes V E) (d : Distance V)

def loss (e : E) := d (r.src e) (r.dst e) ^ 2

def visits (p : V × V) (i : ℕ) (e : E) : ℝ :=
  if r.step p i = some e then 1 else 0

def traffic [Fintype V] (e : E) :=
  ∑ p : V × V, ∑ i ∈ range r.len, r.visits p i e

variable [Fintype E] (hd : IsPseudo d)
include hd
lemma per_step (p : V × V) (i : ℕ) (hi : i < r.len) :
    d (r.path p i) (r.path p (i+1)) ^ 2 =
      ∑ e, r.visits p i e * r.loss d e := by
  have h := r.valid p i hi
  unfold visits
  cases he : r.step p i with
  | none =>
    rw [he] at h
    change r.path p i = r.path p (i+1) at h
    simp [h,hd.self]
  | some e =>
    rw [he] at h
    change r.path p i = r.src e ∧ r.path p (i+1) = r.dst e at h
    simp [h.1,h.2,ite_mul,loss]

lemma pair (p : V × V) :
    d p.1 p.2 ^ 2 ≤ r.len * ∑ e, (∑ i ∈ range r.len, r.visits p i e) * r.loss d e := by
  let _ : PseudoMetricSpace V := hd.space
  let x i := d (r.path p i) (r.path p (i+1))
  have h := pow_le_pow_left₀ dist_nonneg (dist_le_range_sum_dist (r.path p) r.len) 2
  rw [r.first,r.last] at h
  have c : (∑ i ∈ range r.len, x i)^2 ≤
      (r.len:ℝ) * ∑ i ∈ range r.len, x i^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (range r.len) (fun _ => (1:ℝ)) x
  refine (h.trans c).trans_eq ?_
  simp_rw [sum_mul]
  rw [sum_comm (s := univ) (t := range r.len)]
  exact congrArg (fun u : ℝ => (r.len:ℝ)*u)
    (sum_congr rfl fun i hi => r.per_step d hd p i (mem_range.mp hi))

variable [Fintype V]

/-- All ordered pairs, including the diagonal. Every occurrence of an
edge counts, even if one path visits the same edge more than once. -/
theorem total {load : ℝ} (capacity : ∀ e, r.traffic e ≤ load) :
    (∑ p : V × V, d p.1 p.2 ^ 2) ≤ r.len * load * ∑ e, r.loss d e := by
  refine (sum_le_sum (s := univ) (fun p _ => r.pair d hd p)).trans ?_
  rw [← mul_sum,sum_comm,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [mul_sum]
  apply sum_le_sum
  intro e _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (capacity e) (sq_nonneg _)

/-- Convert the counting estimate to the normalized squared-distance
inequality. There are N vertices and N times degree directed slots. -/
theorem comparison [Nonempty V] {load degree γ : ℝ} (pos : 0 < degree)
    (capacity : ∀ e, r.traffic e ≤ load)
    (factor : r.len * load * degree ≤ γ * Fintype.card V) :
    (∑ p : V × V, d p.1 p.2 ^ 2) / (Fintype.card V : ℝ)^2 ≤
      γ / ((Fintype.card V:ℝ) * degree) * ∑ e, r.loss d e := by
  have n : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have cost : 0 ≤ ∑ e, r.loss d e := sum_nonneg fun _ _ => sq_nonneg _
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right (r.total d hd capacity)
    (mul_nonneg n.le pos.le)).trans ?_
  linear_combination (∑ e, r.loss d e) * (Fintype.card V:ℝ) * factor

end Routes
end AtgCheck.Ports
