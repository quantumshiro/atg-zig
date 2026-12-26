import AtgCheck.SegmentMix

/-! On a random subcube of a product, every squared distance is close
in mean to the same multiple of Hamming distance. -/
noncomputable section
namespace AtgCheck.Poincare
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Finset
open scoped BigOperators Classical
local instance : Laws := Laws.hwAssembled

variable {I G : Type} [AddCommGroup G] [Fintype I] [Fintype G]
  (p : Price ℚ (I → G)) {s : Finset I} {t : ℝ}

variable (bit : ∀ a : G, a+a = 0) {j : I} {k : ℕ}

def axis := W p / Fintype.card I
def margin (I : Type) [Fintype I] : ℝ := 20*Fintype.card I+3

include bit

lemma comparable (ht : 0≤t) (i j : I) :
    t * |V p {i} - axis p| ≤ 2*R p j t := by
  have e (l : I) : t*|V p {i}-V p {l}| ≤ 2*R p j t := by
    apply (mul_le_mul_of_nonneg_left (abs_sub_le _ (V p {j}) _) ht).trans
    rw [abs_sub_comm (V p {j}) _,mul_add,two_mul]
    exact add_le_add (same_axis p bit i j ht) (same_axis p bit l j ht)
  have h := sum_le_sum (s:=univ) fun l _ => e l
  have le := mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs (fun l => V p {i}-V p {l}) univ) ht
  rw [mul_sum] at le
  have r := le.trans h
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sum_const,card_univ,nsmul_eq_mul] at r
  let _ : Nonempty I := ⟨j⟩
  have pos : (0:ℝ)<Fintype.card I := by positivity
  apply le_of_mul_le_mul_left _ pos
  rw [mul_left_comm,← abs_of_pos pos,← abs_mul,abs_of_pos pos,mul_sub,axis,mul_div_cancel₀ _ pos.ne']
  exact r

lemma subtotal (ht : 0≤t) (h1 : t≤1) (s : Finset I) (j : I) :
    t * |V p s - s.card * axis p| ≤ (2*Fintype.card I+1)*R p j t := by
  have z := pos p bit j t
  have av := sum_le_sum (s:=s) fun i _ => comparable p bit ht i j
  have le := mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs (fun i => V p {i}-axis p) s) ht
  rw [mul_sum] at le
  have r := le.trans av
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul] at r
  have h := (mul_le_mul_of_nonneg_left (tight p bit s) ht).trans
    (mul_le_of_le_one_left (deficit p bit) h1)
  have pay : loss p ≤ R p j t := by
    apply le_trans _ (budget p j t)
    linarith [deficit p bit,mul_nonneg (sq_nonneg t) (axes p)]
  have count := mul_le_mul_of_nonneg_right
    (show (s.card:ℝ) ≤ Fintype.card I by exact_mod_cast card_le_univ s) z
  apply (mul_le_mul_of_nonneg_left (abs_sub_le _ (∑ i ∈ s, V p {i}) _) ht).trans
  rw [mul_add]
  linarith

lemma ensemble (ht : 0≤t) (h1 : t≤1) (hj : j ∉ s) :
    (𝔼 y, t*|F p s y - s.card * axis p|) ≤ margin I*R p j t := by
  have h := expect_le_expect (s:=univ) fun y _ =>
    mul_le_mul_of_nonneg_left (abs_sub_le (F p s y) (V p s) (s.card * axis p)) ht
  apply h.trans
  simp only [mul_add,expect_add_distrib,Fintype.expect_const]
  unfold margin
  linarith [mixed p bit ht h1 hj,subtotal p bit ht h1 s j]

def corner (e : Fin k ↪ I) (y : Pair I G) (a : Finset (Fin k)) :=
  y.2+mask (a.map e) y.1

omit [Fintype I] [Fintype G] in
lemma parallel (e : Fin k ↪ I) (y : Pair I G) (a b : Finset (Fin k)) :
    corner e y b = corner e y a + mask ((symmDiff a b).map e) y.1 := by
  unfold corner
  rw [add_assoc,add_right_inj]
  ext l
  by_cases h : l ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    by_cases v : i ∈ a <;> by_cases w : i ∈ b <;>
      simp [mask,mem_symmDiff,v,w,bit]
  have away (c : Finset (Fin k)) : l ∉ c.map e :=
    fun m => h (by obtain ⟨i,_,rfl⟩ := mem_map.mp m; exact ⟨i,rfl⟩)
  simp [mask,away]

lemma sample (ht : 0≤t) (h1 : t≤1) (e : Fin k ↪ I) (hj : j ∉ Set.range e)
    (a b : Finset (Fin k)) :
    (𝔼 y, t*|hop p (corner e y a) (corner e y b)
      - (symmDiff a b).card * axis p|) ≤ margin I*R p j t := by
  let s := (symmDiff a b).map e
  have away : j ∉ s := fun m => hj (by obtain ⟨i,_,rfl⟩ := mem_map.mp m; exact ⟨i,rfl⟩)
  apply le_trans _ (ensemble p bit ht h1 away)
  apply le_of_eq
  apply Fintype.expect_equiv (Function.Involutive.toPerm _ (rev_involutive bit (a.map e)))
  intro y
  change _ = t*|F p s (rev (a.map e) y) - s.card * axis p|
  rw [parallel bit e y a b]
  simp only [F,s,rev,card_map,corner]

end AtgCheck.Poincare
