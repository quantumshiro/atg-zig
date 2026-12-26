import AtgCheck.TaskReports

/-! Histograms in §§10.2 and 10.7 separate literal term identities.
Different indices with identical local tables still count separately. -/
namespace AtgCheck.Histogram
open Finset
variable {I K E A : Type} [Fintype I] [Fintype K] [DecidableEq K]

def counts (x : I → K) (k : K) : ℕ := (univ.filter (fun i => x i = k)).card

def sum [AddCommMonoid A] (a : K → A) (m : K → ℕ) := ∑ k, m k • a k

theorem recover [AddCommMonoid A] (x : I → K) (a : K → A) :
    sum a (counts x) = ∑ i, a (x i) := by
  have q := sum_fiberwise_of_maps_to' (s:=univ) (g:=x)
    (fun i _ => mem_univ (x i)) a
  simpa only [sum_const,counts,sum] using q

theorem length (x : I → K) : ∑ k, counts x k = Fintype.card I := by
  simpa [sum] using recover x (fun _ => (1:ℕ))

theorem invariant [AddCommMonoid A] (a : K → A)
    {x y : I → K} (h : counts x = counts y) : ∑ i, a (x i) = ∑ i, a (y i) := by
  rw [← recover,← recover,h]

open scoped Classical in
def profiles (I K : Type) [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] :=
  univ.image (counts (I:=I) (K:=K))

open scoped Classical in
theorem partition [DecidableEq I] [AddCommMonoid A] (f : (I → K) → A) :
    (∑ m ∈ profiles I K, ∑ x with counts x = m, f x) = ∑ x, f x :=
  sum_fiberwise_of_maps_to (fun _ h => mem_image_of_mem _ h) _

open scoped Classical in
theorem retained [DecidableEq I] [AddCommMonoid A] (a : K → ℕ) (b : K → ℕ) (u v : ℕ)
    (f : (I → K) → A) :
    (∑ m ∈ profiles I K,
      if sum a m ≤ u ∧ sum b m ≤ v then ∑ x with counts x = m, f x else 0) =
    ∑ x, if (∑ i, a (x i)) ≤ u ∧ (∑ i, b (x i)) ≤ v then f x else 0 := by
  rw [← partition]
  apply sum_congr rfl
  intro m _
  rw [ite_sum_zero]
  exact sum_congr rfl fun x hx => by
    rw [← recover, ← recover, (mem_filter.mp hx).2]

inductive Class where
  | ordinary | high | low
  deriving DecidableEq

structure Catalog (K E : Type) where
  scale : ℕ
  start : ℕ
  extra : ℕ
  tag : K → Class
  exponent : K → ℤ
  data : K → E → ℕ

namespace Catalog
variable (c : Catalog K E)

def high (k : K) := if c.tag k = .high then c.scale else 0
def low (k : K) := if c.tag k = .low then c.scale else 0
def selector (k : K) := c.start + if c.tag k = .ordinary then 0 else c.extra
def field (e : E) (k : K) := c.selector k + c.data k e

theorem total (x : I → K) :
    sum c.high (counts x) + sum c.low (counts x) ≤ Fintype.card I * c.scale := by
  rw [recover,recover,← sum_add_distrib]
  have h (i : I) : c.high (x i) + c.low (x i) ≤ c.scale := by
    unfold high low
    cases c.tag (x i) <;> simp
  simpa using sum_le_sum (s:=univ) (fun i _ => h i)

theorem widths (x : I → K) (e : E) :
    sum c.selector (counts x) + sum (fun k => c.data k e) (counts x) =
      ∑ i, c.field e (x i) := by
  rw [recover,recover,← sum_add_distrib]
  rfl

theorem exponent_eq (x : I → K) :
    (∑ k, (counts x k:ℤ)*c.exponent k) = ∑ i, c.exponent (x i) := by
  simpa only [sum,nsmul_eq_mul] using recover x c.exponent

end Catalog
end AtgCheck.Histogram
