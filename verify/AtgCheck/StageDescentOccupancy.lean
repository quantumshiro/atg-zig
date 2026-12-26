import AtgCheck.StageDescentMagnitude

noncomputable section
namespace AtgCheck.StageDescent
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Finset Filter
open scoped Classical Topology

open AtgCheck.Transfer.Growth
namespace Series

/-! Powers of two justify all block mergers and final grouping into
replicas. The bound on the bit length is uniform over all descriptors. -/

variable {A n w b : ℕ} {a κ : ℝ}

theorem side_bits (A b k C : ℕ) (ha : 0 ≤ a) (hk : 0 ≤ κ) (hw : 13 ≤ κ*w) :
    ∃ d : ℕ, ∀ᶠ n in atTop, ∀ (r : Ready A w b n) (Y : ℝ), 0 ≤ Y → Y ≤ e A n * hp A n →
      ∀ i ≤ r.schedule.J, ∀ E : ℕ, E ≤ e A n → e A n ≤ 128*E →
        Reserve.bits k C (budget A a κ n Y i) E ≤ n*d := by
  obtain ⟨d,hd⟩ := exists_nat_gt ((A:ℝ)+3*κ+1)
  refine ⟨d,?_⟩
  filter_upwards [(hp_top zero_lt_one).eventually
    (eventually_ge_atTop ((Reserve.factor k C:ℝ)*32768*128))] with n hn
  intro r Y hy cap i hi E hE he
  let W := budget A a κ n Y i
  have l : E ≤ W := hE.trans ((start_low hk hy).trans (volume.lower ..))
  have p : (0:ℝ) < E := Nat.cast_pos.mpr (by have := epos (A:=A) (n:=n); omega)
  have u : (Reserve.side k C W E:ℝ)*E ≤ (Reserve.factor k C:ℝ)*W :=
    by exact_mod_cast Reserve.upper l
  have f := polynomial r ha hk hw hy cap hi
  have e' : (e A n:ℝ) ≤ 128 * E := by exact_mod_cast he
  have h0 : 0 < hp (A+3*κ) n := hp_pos
  have t : (Reserve.side k C W E:ℝ) ≤ (H d n:ℝ) := by
    rw [←hp_nat]
    apply le_trans _ (power.mono hd.le)
    change _ ≤ hp (_ + 1) n
    rw [hp_add]
    apply le_of_mul_le_mul_right _ p
    calc
      _ ≤ _ := u
      _ ≤ (Reserve.factor k C:ℝ)*(32768*(128*E)*hp (A+3*κ) n) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact f.trans (by gcongr)
      _ = ((Reserve.factor k C:ℝ)*32768*128)*(hp (A+3*κ) n*E) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hn (mul_nonneg h0.le p.le)).trans_eq (by ring)
  have z : 2^Reserve.bits k C W E ≤ (2:ℕ)^(n*d) :=
    by exact_mod_cast (show (Reserve.side k C W E:ℝ) ≤ (H d n:ℝ) from t)
  exact (Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)).mp z

theorem occupancy {d k l j : ℕ} {q : ℕ → ℕ} (hj : j ≤ n+1)
    (h : ∀ i < j, q i ≤ n*d) :
    ∑ i ∈ range j, (l+k*q i) ≤ (l+k*d)*(n+1)^2 := by
  refine (sum_le_sum (s:=range j) (fun i hi =>
    Nat.add_le_add_left (Nat.mul_le_mul_left k (h i (mem_range.mp hi))) l)).trans ?_
  rw [sum_const,card_range,smul_eq_mul]
  have u : l+k*(n*d) ≤ (l+k*d)*(n+1) := by nlinarith [Nat.zero_le (k*d), Nat.zero_le (l*n)]
  exact (Nat.mul_le_mul hj u).trans_eq (by ring)

/-- Any fixed number of complete descents, including previously
occupied bits and the factor h^K for SIMD grouping. -/
theorem fit (L K : ℕ) : ∀ᶠ n in atTop, L*(n+1)^2 + n*K ≤ n^4 := by
  filter_upwards [enough (4*L+K),eventually_ge_atTop 1] with n hn h1
  have a : (n+1)^2 ≤ 4*n^2 := by nlinarith
  nlinarith only [hn,Nat.mul_le_mul_left L a,Nat.mul_le_mul_right K (by nlinarith : n ≤ n^2)]

theorem replicas (L K : ℕ) : ∀ᶠ n in atTop, ∀ u ≤ L*(n+1)^2,
    ∃ t : ℕ, 2^u * H K n * t = T n ∧ 0 < t := by
  filter_upwards [fit L K] with n hn
  intro u hu
  have span : u+n*K ≤ n^4 := by omega
  refine ⟨2^(n^4-(u+n*K)),?_,by positivity⟩
  rw [H,T,←pow_add,←pow_add,Nat.add_sub_of_le span]

end Series
end AtgCheck.StageDescent
