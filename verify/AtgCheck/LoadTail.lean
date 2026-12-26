import AtgCheck.Incidences

/-! Maximum, root mean square, clipped second moment and means
over translates of lane slices in (10.4). -/
noncomputable section
namespace AtgCheck.Dose
open Finset
open scoped BigOperators Classical
variable {I J K L P : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype P]
  {c d a b m U : ℝ} {u : J → K → I} {v : L → P → J}
  {x : I → ℝ} {y : J → ℝ} {z : L → ℝ}

theorem tail (f : Uses u c) (h : Local u a m x y) (ha : 0≤a) (hm : m≤U) :
    (∑ j, excess (y j) (a*(1+Fintype.card K)*U)^2) ≤
      a^2*Fintype.card K*c*∑ i, excess (x i) U^2 := by
  apply moments (x:=fun i => excess (x i) U) (a:=a) f _ (fun _ => le_max_right ..)
  intro j
  have e : (∑ k, x (u j k)) ≤ ∑ k, (U+excess (x (u j k)) U) := by
    apply sum_le_sum
    intro k _
    linarith [show x (u j k) - U ≤ excess (x (u j k)) U from le_max_left ..]
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at e
  apply max_le
  · have t := (h j).trans (mul_le_mul_of_nonneg_left (add_le_add hm e) ha)
    linarith
  · exact mul_nonneg ha (sum_nonneg fun _ _ => le_max_right ..)

theorem second [Nonempty K] (f : Uses u c) (h : Local u a m x y)
    (ha : 0≤a) (hm : 0≤m) (hx : ∀ i, m≤x i) (hy : ∀ j, 0≤y j) :
    (∑ j, y j^2) ≤ (2*a)^2*Fintype.card K*c*∑ i, x i^2 := by
  apply moments (a:=2*a) f _ hy
  intro j
  let k := Classical.arbitrary K
  have e := (hx (u j k)).trans (single_le_sum (f:=fun t => x (u j t))
    (fun t _ => hm.trans (hx (u j t))) (mem_univ k))
  linarith [h j,mul_le_mul_of_nonneg_left e ha]

theorem rms [Nonempty K] [Nonempty I] [Nonempty J] (f : Uses u c) (h : Local u a m x y)
    (ha : 0≤a) (hm : 0≤m) (hx : ∀ i, m≤x i) (hy : ∀ j, 0≤y j) :
    Real.sqrt (𝔼 j, y j^2) ≤
      Real.sqrt ((2*a)^2*Fintype.card K*c*Fintype.card I/Fintype.card J) *
        Real.sqrt (𝔼 i, x i^2) := by
  rw [← Real.sqrt_mul' _ (expect_nonneg fun i _ => sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [div_mul_eq_mul_div,mul_assoc _ (Fintype.card I:ℝ),Fintype.card_mul_expect,
    Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (second f h ha hm hx hy) (by positivity)

structure Slices (I J K L P : Type) where
  base : J → K → I
  lane : J → K → (P ↪ L)

def Slices.get (s : Slices I J K L P) (jp : J × P) (k : K) :=
  (s.base jp.1 k,s.lane jp.1 k jp.2)

variable {N Q R : Type}

def Slices.thenDo (s : Slices I J K L P) (t : Slices J N Q P R) : Slices I N (Q × K) L R where
  base n q := s.base (t.base n q.1) q.2
  lane n q := (t.lane n q.1).trans (s.lane (t.base n q.1) q.2)

omit [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype P] in
lemma Slices.chain (s : Slices I J K L P) (t : Slices J N Q P R) :
    (s.thenDo t).get = join s.get t.get := rfl

omit [Fintype I] [Fintype J] in
theorem base_mean [Nonempty P] {s : Slices I J K L P} {w : I × L → ℝ} {z : J × P → ℝ}
    (h : Local s.get a m w z) (ha : 0≤a) (hx : ∀ i, 0≤w i)
    (mean : ∀ i, (𝔼 l, w (i,l)) ≤ U) (j : J) :
    (𝔼 p, z (j,p)) ≤ a*(m+(Fintype.card K:ℝ)*((Fintype.card L:ℝ)*U/Fintype.card P)) := by
  have row (k) : (𝔼 p, w (s.get (j,p) k)) ≤ Fintype.card L*U/Fintype.card P := by
    let f l := w (s.base j k,l)
    have sm : (∑ p, f (s.lane j k p)) ≤ ∑ l, f l := by
      rw [← sum_image (s.lane j k).injective.injOn]
      exact sum_le_univ_sum_of_nonneg (fun _ => hx _)
    rw [Fintype.expect_eq_sum_div_card]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sm.trans
    rw [← Fintype.card_mul_expect]
    exact mul_le_mul_of_nonneg_left (mean _) (by positivity)
  have le := expect_le_expect (s:=univ) fun p _ => h (j,p)
  rw [← mul_expect,expect_add_distrib,Fintype.expect_const,expect_sum_comm] at le
  have val := sum_le_sum (s:=univ) fun k _ => row k
  rw [sum_const,card_univ,nsmul_eq_mul] at val
  exact le.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl val) ha)

end AtgCheck.Dose
