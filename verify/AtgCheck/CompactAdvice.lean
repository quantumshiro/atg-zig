import AtgCheck.CompactEstimate

/-! Both tables are chosen in advance, independently of the active set.
The first bank leaves at most threshold c M unmatched records. Every
nonempty subset of that size has an exposed edge in the second bank. -/
noncomputable section
namespace AtgCheck.Compact
open scoped Classical
open Finset
variable {n m d c M t a b : ℕ}

theorem primary (hc : 0 < c) (hm : 0 < M) (hn : n ≤ c*M) :
    ∃ f : Table n (10*M) (degree c), ∀ s, (s : Finset (Fin n)).card = threshold c M+1 →
      9*M < (nb f s).card := by
  let U := Table n (10*M) (degree c)
  have pos : (0:ℝ) < (Fintype.card U : ℝ) := by
    simp only [U,Table,Fintype.card_fun,Fintype.card_fin]
    positivity
  have small := (estimate (by positivity : 0 < 10*M) n (degree c) (threshold c M+1) (9*M)).trans_lt
    (mul_lt_of_lt_one_left pos (greedy_bound hc hm hn))
  have h : (events n (10*M) (degree c) (threshold c M+1) (9*M)).card < (univ : Finset U).card := by
    rw [card_univ]
    exact_mod_cast small
  obtain ⟨f,_,clean⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨f,avoid clean (by omega)⟩

lemma geometric (k : ℕ) : ∑ i ∈ range k, (1/2:ℝ)^(i+1) < 1 := by
  have eq : (∑ i ∈ range k, (1/2:ℝ)^(i+1)) + (1/2:ℝ)^k = 1 := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,pow_succ]
      linarith
  linarith only [eq,show 0 < (1/2:ℝ)^k by positivity]

lemma small_domain (hc : 0 < c) (h : t ≤ threshold c M) : 3*t ≤ 2*M := by
  have le : t*(128*c) ≤ M := (Nat.le_div_iff_mul_le (by positivity)).mp h
  have g := Nat.mul_le_mul_left t (show 3 ≤ 128*c by omega)
  rw [mul_comm t 3] at g
  omega

theorem secondary (hc : 0 < c) (hm : 0 < M) (hn : n ≤ c*M) :
    ∃ f : Table n (2*M) 6, ∀ s, 0 < (s : Finset (Fin n)).card →
      s.card ≤ threshold c M → 3*s.card < (nb f s).card := by
  let U := Table n (2*M) 6
  let fail := fun i => events n (2*M) 6 (i+1) (3*(i+1))
  let k := threshold c M
  have pos : (0:ℝ) < (Fintype.card U : ℝ) := by
    simp only [U,Table,Fintype.card_fun,Fintype.card_fin]
    positivity
  have small : (((range k).biUnion fail).card : ℝ) < Fintype.card U := by
    apply lt_of_le_of_lt (Nat.cast_le.mpr card_biUnion_le)
    rw [Nat.cast_sum]
    apply lt_of_le_of_lt (b:=(∑ i ∈ range k,(1/2:ℝ)^(i+1)) * Fintype.card U) _
      (mul_lt_of_lt_one_left pos (geometric k))
    rw [sum_mul]
    exact Finset.sum_le_sum fun j hj => (estimate (by positivity : 0 < 2*M) n 6 (j+1) _).trans
      (mul_le_mul_of_nonneg_right (peeling_bound hc hm hn (by omega) (mem_range.mp hj)) pos.le)
  have h : ((range k).biUnion fail).card < (univ : Finset U).card := by
    rw [card_univ]
    exact_mod_cast small
  obtain ⟨f,_,clean⟩ := exists_mem_notMem_of_card_lt_card h
  refine ⟨f,?_⟩
  intro s lo hi
  apply avoid (a:=s.card) _ (small_domain hc hi) s rfl
  intro bad
  apply clean
  apply mem_biUnion.mpr
  refine ⟨s.card-1,mem_range.mpr (by unfold k;omega),?_⟩
  simpa only [fail,Nat.sub_add_cancel lo] using bad

end AtgCheck.Compact
