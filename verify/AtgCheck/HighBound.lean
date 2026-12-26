import AtgCheck.HighProfile

/-! The finite-threshold lower bound of Theorem 6.1.
The threshold is existential. Subdivision and the loss per block are explicit. -/
noncomputable section
namespace AtgCheck.High
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter
open scoped Classical Pointwise

variable {E K : Type} {s : Finset E} {n : ℕ}

lemma fee_nonneg (m : Mode) (h : ℕ) : 0 ≤ precisionCost m h := by
  cases m with
  | none => exact le_rfl
  | some d => exact Real.logb_nonneg (by norm_num) (by linarith [(Nat.cast_nonneg (α := ℝ) h)])

lemma subdivision {H N q : ℕ} (hH : 0 < H) (hN : (q+1)*H ≤ N) :
    let n := N / H
    q < n ∧ n ≤ N ∧ (H : ℝ) ≤ (N : ℝ) / n ∧ (N : ℝ) / n ≤ 2 * H := by
  have hn := (Nat.le_div_iff_mul_le hH).mpr hN
  let n := N / H
  have h1 : 1 ≤ n := le_trans (Nat.succ_pos q) hn
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr h1
  refine ⟨hn,Nat.div_le_self _ _,(le_div_iff₀ hp).mpr ?_,(div_le_iff₀ hp).mpr ?_⟩
  · exact_mod_cast Nat.mul_div_le N H
  suffices N ≤ 2 * H * n by exact_mod_cast this
  calc
    N ≤ n * H + H := (Nat.lt_div_mul_add hH).le
    _ ≤ n * H + n * H := Nat.add_le_add_left (Nat.le_mul_of_pos_left H h1) _
    _ = 2 * H * n := by ring

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma discounted {b : Bundle E} (hb : b.On s) {R ε c : ℝ} {H N q : ℕ}
    (hε : 0 < ε) (hH : 0 < H) (over : overhead s ≤ ε * H) (hN : (q+1)*H ≤ N)
    (load : b.load ≤ R*N) {m : Mode} (hm : Valid m) [RCLike K] {h : ℕ} {x : b.Index → K}
    (near : Near m (q*N) h (b.Y K) x) (hc : 0 ≤ c) (cost : Cost W s (tensorObj b.layout x) c)
    (bad : c + W s * precisionCost m h + ε * N < b.charge W) [Nonempty s] :
    ∃ r : Profile s, r ≤ limit s (|R| * (2 * H)) ∧ Expensive r.1 r.2.1 r.2.2 ∧
      Sample K m r.1 r.2.1 r.2.2 q := by
  let n := N / H
  obtain ⟨hq,le,lo,hi⟩ := subdivision hH hN
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hq
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have small : b.load / n ≤ |R| * (2 * H) := calc
    _ ≤ |R| * N / n := div_le_div_of_nonneg_right
      (load.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) hp.le
    _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)
  let z := precisionCost m h
  have hz : 0 ≤ z := fee_nonneg m h
  have gap : c + W s * z < b.charge W :=
    (le_add_of_nonneg_right (show 0 ≤ ε*N by positivity)).trans_lt bad
  have e := limits hb hc hz gap hn small
  have gap' : (c + W s * z) / n + overhead s < b.charge W / n := by
    have hdiv := div_lt_div_of_pos_right bad hp
    rw [add_div, mul_div_assoc ε] at hdiv
    exact lt_of_le_of_lt (add_le_add le_rfl
      (over.trans (mul_le_mul_of_nonneg_left lo hε.le))) hdiv
  exact ⟨_,e,gap_survives hb hc hz n gap',n,hq.le,h,(div_le_iff₀ hp).mp (Nat.le_ceil _),
    restricted hb (blocks_le hb hn) (near.weaken hm (Nat.mul_le_mul_left q le) le_rfl)
      cost hn⟩

theorem estimate (K : Type) [RCLike K] (m : Mode) (hm : Valid m)
    (s : Finset E) (R ε : ℝ) (hε : 0 < ε) :
    ∃ Q n₀ : ℕ, ∀ n ≥ n₀, ∀ (b : Bundle E), b.On s → b.load ≤ R * n →
      ∀ (x : b.Index → K) (h : ℕ), Near m (Q*n) h (b.Y K) x →
        ∀ (c : ℝ), 0 ≤ c → Cost W s (tensorObj b.layout x) c →
          b.charge W ≤ c + W s * precisionCost m h + ε * n := by
  by_cases hs : 1 < s.card
  · have : Nontrivial s :=
      Set.nontrivial_coe_sort.mpr (Finset.nontrivial_coe.mpr (Finset.one_lt_card_iff_nontrivial.mp hs))
    obtain ⟨H,hH⟩ := exists_nat_gt (max 0 (overhead s / ε))
    obtain ⟨hp,ho⟩ := max_lt_iff.mp hH
    have hpos : 0 < H := by exact_mod_cast hp
    by_contra! fails
    apply finite_profiles K hm (limit s (|R| * (2 * H)))
    intro q
    obtain ⟨N,hN,b,hb,load,x,h,near,c,hc,cost,bad⟩ := fails q ((q+1)*H)
    exact discounted hb hε hpos ((div_lt_iff₀' hε).mp ho).le hN load hm near hc cost bad
  have zero : W s = 0 := by
    rcases s.eq_empty_or_nonempty with e|ne
    · rw [e,W_empty]
    obtain ⟨a,e⟩ := Finset.card_eq_one.mp (le_antisymm (not_lt.mp hs) (Finset.card_pos.mpr ne))
    rw [e,W_singleton]
  refine ⟨0,0,fun n _ b hb _ _ _ _ c hc _ => (charge_le b hb).trans ?_⟩
  rw [zero,zero_mul,zero_mul]
  positivity

theorem bound : Copy.High where
  bound K _ _ _ _ _ _ _ _ _ := estimate K

end AtgCheck.High
