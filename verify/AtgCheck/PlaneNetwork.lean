import AtgCheck.PlaneSign

/-! Expanding local tables inside an arbitrary finite weighted
contraction. Levels are shared across every entry of their table. -/
namespace AtgCheck.Planes
open Finset
variable {h j i k n x : ℕ}

theorem band (a b : ℕ) (p : a ≤ b) :
    ∑ i ∈ Ico a b, (2:ℤ)^i = 2^b - 2^a := by
  have g (m) : ∑ i ∈ range m, (2:ℤ)^i = 2^m - 1 := by
    simpa using geom_sum_mul (2:ℤ) m
  rw [sum_Ico_eq_sub _ p,g,g]
  ring

/-- Every unoccupied interval [a,b) has a single common digit. -/
theorem constant (d : ℕ → ℤ) (z : ℤ) {a b : ℕ}
    (free : ∀ i ∈ Ico a b, d i=0) (e : i ∈ Ico a b) :
    lookup d z i = lookup d z a := by
  obtain ⟨l,r⟩ := mem_Ico.mp e
  have g : ∀ k, a ≤ k → k < i → aligned d z k = 0 := fun k h t => by
    simp [aligned,free _ (mem_Ico.mpr ⟨h,t.trans r⟩)]
  simp only [lookup,bit,gap _ l g,aligned,free i e,
    free a (mem_Ico.mpr ⟨le_rfl,l.trans_lt r⟩)]

theorem run (z : ℤ) (a b : ℕ) (p : a ≤ b)
    (stable : ∀ i ∈ Ico a b, signed z i = signed z a) :
    ∑ i ∈ Ico a b, (2:ℤ)^i*signed z i = (2^b - 2^a)*signed z a := by
  rw [← band a b p,sum_mul]
  exact sum_congr rfl fun _ e => by rw [stable _ e]

variable {I P : Type*} [Fintype I] [Fintype P] [DecidableEq I]

/-- The same identity applies to any exact grouped expansion, with
one common weight and one table per local index. -/
theorem expand {R : Type*} [CommSemiring R] {K : I → Type*} [∀ i, Fintype (K i)]
    (w : P → R) (T : I → P → R) (f : (i : I) → K i → R) (v : (i : I) → K i → P → R)
    (local_eq : ∀ i p, ∑ j, f i j * v i j p = T i p) :
    ∑ p, w p * ∏ i, T i p =
      ∑ k : (i : I) → K i, (∏ i, f i (k i)) * (∑ p, w p * ∏ i, v i (k i) p) := by
  simp_rw [← local_eq,Fintype.prod_sum,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun p _ => by
    rw [prod_mul_distrib]; ring

/-- Section 10, after local summations. The external exponent increases
by the sum of all chosen levels, independently of the internal path. -/
theorem network (w : P → ℤ) (T : I → P → ℤ) (n : I → ℕ)
    (bound : ∀ i p, (T i p).natAbs < 2^(n i)) :
    ∑ p, w p * ∏ i, T i p =
      ∑ k : (i : I) → Fin (n i), (2:ℤ)^(∑ i, (k i).val) *
        (∑ p, w p * ∏ i, signed (T i p) (k i)) := by
  have e := expand (K:=fun i => Fin (n i)) w T (fun _ j => (2:ℤ)^j.val)
    (fun i j p => signed (T i p) j.val) (fun i p => by
      exact (Fin.sum_univ_eq_sum_range (fun j => (2:ℤ)^j * signed (T i p) j)
        (n i)).trans (restore (bound i p)))
  simpa only [prod_pow_eq_pow_sum] using e

end AtgCheck.Planes
