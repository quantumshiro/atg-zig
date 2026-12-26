import AtgCheck.FeedbackCyclic

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

namespace Balance

/-! A common assignment balances all coordinates at once. The
unmatched task in each joint bucket is charged at most M. -/

variable {I G : Type} {T : ℕ} [NeZero T] {z : I → ℝ} {ρ M : ℝ}

theorem difference (s t : Finset I) (h : s.card ≤ t.card+1) (cap : 0 ≤ M)
    (lo : ∀ i, 0 ≤ z i) (hi : ∀ i, z i ≤ M) (pos : 0 ≤ ρ)
    (near : ∀ i ∈ s, ∀ j ∈ t, z i ≤ (1+ρ)*z j) :
    ∑ i ∈ s, z i ≤ (1+ρ)*(∑ i ∈ t, z i)+M := by
  rcases s.eq_empty_or_nonempty with rfl|ne
  · rw [sum_empty]
    exact add_nonneg (mul_nonneg (by positivity) (sum_nonneg fun j _ => lo j)) cap
  obtain ⟨i,he,max⟩ := s.exists_max_image z ne
  have a := sum_le_card_nsmul s z (z i) max
  rw [nsmul_eq_mul] at a
  have b := sum_le_sum (near i he)
  rw [sum_const,nsmul_eq_mul,←mul_sum] at b
  have k : (s.card:ℝ) ≤ t.card+1 := by exact_mod_cast h
  nlinarith only [mul_le_mul_of_nonneg_right k (lo i),a,b,hi i]

variable [Fintype I] [LinearOrder I] [Fintype G]

def load (g : I → G) (z : I → ℝ) (a : Fin T) :=
  ∑ i ∈ univ.filter (cyclic T g · = a), z i

def mean (T : ℕ) (z : I → ℝ) := (∑ i, z i)/(T:ℝ)

lemma expand (g : I → G) (z : I → ℝ) (a : Fin T) :
    load g z a = ∑ k, ∑ i ∈ block g k a, z i := by
  rw [load,←sum_fiberwise _ g]
  exact sum_congr rfl fun _ _ => sum_congr
    (by ext; simp [row,block,and_comm]) fun _ _ => rfl

lemma pair (g : I → G) (a b : Fin T) (cap : 0 ≤ M)
    (lo : ∀ i, 0 ≤ z i) (hi : ∀ i, z i ≤ M) (pos : 0 ≤ ρ)
    (near : ∀ i j, g i = g j → z i ≤ (1+ρ)*z j) :
    load g z a ≤ (1+ρ)*load g z b + Fintype.card G*M := by
  have h (k : G) (_ : k ∈ univ) := difference (block g k a) (block g k b) (one g k a b)
    cap lo hi pos (fun i e j d => near i j
      ((mem_filter.mp (mem_filter.mp e).1).2.trans (mem_filter.mp (mem_filter.mp d).1).2.symm))
  rw [expand,expand]
  simpa only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum] using sum_le_sum h

omit [LinearOrder I] in
lemma average {f : Fin T → ℝ} (pos : 0 ≤ ρ) (h : ∀ a b, f a ≤ (1+ρ)*f b+M)
    (a : Fin T) : |f a - mean T f| ≤ ρ * mean T f+M := by
  have t : 0 < (T:ℝ) := by exact_mod_cast NeZero.pos T
  let v := mean T f
  have eq : ∑ i, f i = (T:ℝ)*v := (mul_div_cancel₀ _ t.ne').symm
  have k := sum_le_sum (s:=univ) (fun b _ => h a b)
  have m := sum_le_sum (s:=univ) (fun b _ => h b a)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum,eq] at k
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,eq] at m
  have up : f a ≤ (1+ρ)*v+M := le_of_mul_le_mul_left (by linarith only [k]) t
  have dn : v ≤ (1+ρ)*f a+M := le_of_mul_le_mul_left m t
  change |f a-v| ≤ ρ*v+M
  rw [abs_le]
  constructor
  · by_cases e : f a ≤ v
    · nlinarith only [dn,mul_le_mul_of_nonneg_left e pos]
    linarith only [up,e]
  linarith

theorem balanced (g : I → G) (a : Fin T) (cap : 0 ≤ M)
    (lo : ∀ i, 0 ≤ z i) (hi : ∀ i, z i ≤ M) (pos : 0 ≤ ρ)
    (near : ∀ i j, g i = g j → z i ≤ (1+ρ)*z j) :
    |load g z a - mean T z| ≤ ρ * mean T z + Fintype.card G*M := by
  have eq : mean T (fun b : Fin T => load g z b) = mean T z := by
    rw [mean,mean]
    exact congrArg (·/(T:ℝ)) (sum_fiberwise univ (cyclic T g) z)
  rw [←eq]
  exact average pos (fun a b => pair g a b cap lo hi pos near) a


/-- Work, each direction, both ends of messages and auxiliary
description length are coordinates of the same finite vector. -/
theorem joint {D : Type} [Fintype D] {b L : ℕ} (l : 0 < L)
    (w : I → D → ℕ) (size : ∀ i d, w i d < 2^b)
    (cap : 0 ≤ M) (hi : ∀ i d, (w i d:ℝ) ≤ M) :
    ∃ g : I → D → Bin b L, ∀ (a : Fin T) (d : D),
      |load g (fun i => w i d) a - mean T (fun i => w i d)| ≤
        (L:ℝ)⁻¹ * mean T (fun i => w i d) + ↑((b*(2*L)+1)^Fintype.card D:ℕ)*M := by
  let g (i : I) (d : D) := bin l (size i d)
  refine ⟨g,fun a d => ?_⟩
  rw [←groups]
  exact balanced g a cap (fun _ => Nat.cast_nonneg _) (fun i => hi i d) (by positivity)
    (fun i j e => ratio l (size i d) (size j d) (congrFun e d))


end Balance
end AtgCheck.Feedback
