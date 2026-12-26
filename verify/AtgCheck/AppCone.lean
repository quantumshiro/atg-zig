import AtgCheck.AppPlacements
import OAI.NumberTheory.Transcendence.TensorRate.RecessionProofs

/-! Convexity on all whole flats and sublinearity for homogeneous
systems. Recession gives a lower and an upper homogeneous system. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Conic (p : Price K E) : Prop where
  dist_eq : p.d = dist
  scales : ConeRates (p : Obj K E → ℝ)

local instance : PriceHull := PriceHull.holds
local instance : Recession := Recession.holds

lemma bracket (p : Price K E) (hp : p.d = dist) :
    ∃ q s : Price K E, Conic q ∧ Conic s ∧ (∀ x, q x ≤ p x) ∧ (∀ x, p x ≤ s x) := by
  obtain ⟨q,d,c,h,_⟩ := Recession.down p hp
  obtain ⟨s,e,f,g,_⟩ := Recession.up p hp
  exact ⟨q,s,⟨d,c⟩,⟨e,f⟩,h,g⟩

variable [Fintype I] [LinearOrder I] [Fintype R] [LinearOrder R]
  (v : Columns K I R) (p : Price K E) (a b : I → Pos E)

lemma award_convex (hp : p.d = dist) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (n : ℕ) (k : Degree I) :
    award v p (fun i => (1-t) • a i + t • b i) n k ≤
      (1-t) * award v p a n k + t * award v p b n k := by
  have h := Expand.convex hp (object (determinant v) id n k)
    (fun i => (a i).1) (fun i => (b i).1) ht
  rw [object_place,object_place,object_place] at h
  simp only [award,value,score,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left h log_pos.le]

theorem joint (hv : spans v) (hp : p.d = dist) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Φ v p (fun i => (1-t) • a i + t • b i) ≤
      (1-t) * Φ v p a + t * Φ v p b := by
  refine limit_upper _ _ _ hv fun n hn k hk => (award_convex _ _ _ _ hp ht _ _).trans ?_
  have x := mul_le_mul_of_nonneg_left (award_upper v p a hv hn hk) (sub_nonneg.mpr ht.2)
  have y := mul_le_mul_of_nonneg_left (award_upper v p b hv hn hk) ht.1
  linarith only [x,y]

lemma price_scale (hp : Conic p) (x : Obj K E) {t : ℝ} (ht : 0 ≤ t) :
    p (Obj.map (t • ·) x) = t * p x := by
  rcases ht.eq_or_lt with h|h
  · subst t
    simp only [zero_smul,p.colocate,zero_mul]
  exact hp.scales _ h x

lemma award_scale (hp : Conic p) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (k : Degree I) :
    award v p (fun i => t • b i) n k = t * award v p b n k := by
  have h := price_scale p hp (object (determinant v) (fun i => (b i).1) n k) ht
  rw [object_map] at h
  simp only [Function.comp_def] at h
  simp only [award,value,score,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,h,
    mul_assoc,← mul_sum]
  ring

lemma scale_le (hv : spans v) (hp : Conic p) {t : ℝ} (ht : 0 ≤ t) :
    Φ v p (fun i => t • b i) ≤ t * Φ v p b := by
  refine limit_upper _ _ _ hv fun n hn k hk => ?_
  rw [award_scale _ _ _ hp ht,mul_left_comm (n:ℝ)]
  exact mul_le_mul_of_nonneg_left (award_upper v p b hv hn hk) ht

theorem scale (hv : spans v) (hp : Conic p) {t : ℝ} (ht : 0 ≤ t) :
    Φ v p (fun i => t • b i) = t * Φ v p b := by
  refine le_antisymm (scale_le _ _ _ hv hp ht) ?_
  rcases ht.eq_or_lt with h|h
  · subst t
    rw [zero_mul]
    have h := scale_le v p (fun i => (0:ℝ) • b i) hv hp (show 0 ≤ (2:ℝ) by norm_num)
    simp only [zero_smul,smul_zero] at h ⊢
    linarith
  have g := scale_le v p (fun i => t • b i) hv hp (inv_nonneg.mpr ht)
  simp only [inv_smul_smul₀ h.ne'] at g
  exact (le_inv_mul_iff₀ h).mp g

theorem add_le (hv : spans v) (hp : Conic p) :
    Φ v p (fun i => a i + b i) ≤ Φ v p a + Φ v p b := by
  have g := joint v p a b hv hp.dist_eq (show 1/2 ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num)
  rw [show (1:ℝ) - 1/2 = 1/2 by norm_num] at g
  simp only [← smul_add] at g
  rw [scale v p _ hv hp (by norm_num)] at g
  linarith

end AtgCheck.Scored
