import AtgCheck.MotifPayload

/-! At a fixed histogram, sum the outputs of the six parties over the
literal selector strings and all eight payloads. The result is the sum
over the distinct orderings of products of separate contractions. -/
noncomputable section
namespace AtgCheck.Motif.Select
open Finset
open scoped Classical
variable {K : Type} [Fintype K] [DecidableEq K] {r : ℕ}

variable (m : K → ℕ) (d : K → Fin 8 → ℕ) (c : Histogram.Code K)

abbrev Maps (r : ℕ) (d : K → Fin 8 → ℕ) :=
  (j : Fin r) → (k : K) → Site → Chunk d k → ℤ

variable (v : Maps r d)

def image (j : Fin r) (k : K) : ℤ :=
  ∑ b, ∏ s, v j k s b

def data (x : Payload m d) (s : Site) (w : Orders r m) : ℤ :=
  ∏ j, v j (w.val j) s (split m d w x j)

def tensor : ℤ :=
  ∑ x : Payload m d, ∑ z : Fin 8 → Bits (headSize m c),
    ∏ s, localValue (codes m c r) z s (data m d v x s)

lemma independent (w : Orders r m) :
    ∑ x, ∏ s, data m d v x s w = ∏ j, image d v j (w.val j) := by
  simp only [data,image,Fintype.prod_sum]
  refine Fintype.sum_equiv (split m d w) _ _ fun x => ?_
  rw [prod_comm]

theorem ordered :
    tensor m d c v = ∑ w : Orders r m, ∏ j, image d v j (w.val j) := by
  simp only [tensor,selector]
  rw [sum_comm]
  exact sum_congr rfl fun w _ => independent m d v w

theorem counted :
    tensor m d c v = ∑ w : Fin r → K with Histogram.counts w = m, ∏ j, image d v j (w j) := by
  rw [ordered]
  rw [sum_subtype _ (show ∀ w : Fin r → K,
    w ∈ univ.filter (fun x => Histogram.counts x = m) ↔ Histogram.counts w=m by simp)]

theorem common_power (p : K → ℤ) :
    (2:ℚ)^Histogram.sum p m * tensor m d c v =
    ∑ w : Fin r → K with Histogram.counts w = m, ∏ j, (2:ℚ)^p (w j) * image d v j (w j) := by
  rw [counted,Int.cast_sum,mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [prod_mul_distrib,Int.cast_prod,← (mem_filter.mp hw).2, Histogram.recover]
  congr 1
  induction (univ : Finset (Fin r)) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,zpow_add₀ (by norm_num : (2:ℚ) ≠ 0),ih]

theorem restored (p : K → ℤ) (X : Fin r → ℚ)
    (term : ∀ j, X j = ∑ k, (2:ℚ)^p k * image d v j k) :
    ∑ h ∈ Histogram.profiles (Fin r) K, (2:ℚ)^Histogram.sum p h * tensor h d c v =
      ∏ j, X j := by
  simp only [common_power,term,Fintype.prod_sum]
  exact Histogram.partition (fun w : Fin r → K => ∏ j, (2:ℚ)^p (w j) * image d v j (w j))

end AtgCheck.Motif.Select
