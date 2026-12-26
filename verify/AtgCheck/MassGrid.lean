import AtgCheck.Mass
import Mathlib.Order.Interval.Finset.Basic

/-! Upper rounding of the demand and lower rounding of the dual
optimizer on a common rational grid. -/
noncomputable section
namespace AtgCheck.Widths
open Finset
open scoped Classical
variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T]

def decode (d : ℕ) (n : I → ℕ) (i : I) : ℝ := (n i:ℝ)/d
def up (d : ℕ) (x : I → ℝ) (i : I) : ℕ := ⌈x i*d⌉₊
def down (d : ℕ) (x : I → ℝ) (i : I) : ℕ := ⌊x i*d⌋₊
def one (p : I → ℝ) := Real.sqrt (E p (fun _ => 1))

variable {p : I → ℝ} {l : ℝ} {d : ℕ}

omit [Fintype I] in
lemma upper (hd : 0<d) {x : I → ℝ} (hx : ∀ i, 0≤x i) (i : I) :
    x i ≤ decode d (up d x) i ∧ decode d (up d x) i ≤ x i + 1/d := by
  have pos : (0:ℝ) < d := by positivity
  refine ⟨(le_div_iff₀ pos).mpr (Nat.le_ceil _),(div_le_iff₀ pos).mpr ?_⟩
  rw [add_mul,div_mul_cancel₀ _ pos.ne']
  exact (Nat.ceil_lt_add_one (mul_nonneg (hx i) pos.le)).le

omit [Fintype I] in
lemma lower (hd : 0<d) {x : I → ℝ} (hx : ∀ i, 0≤x i) (i : I) :
    decode d (down d x) i ≤ x i ∧ x i ≤ decode d (down d x) i + 1/d := by
  have pos : (0:ℝ) < d := by positivity
  refine ⟨(div_le_iff₀ pos).mpr (Nat.floor_le (mul_nonneg (hx i) pos.le)),?_⟩
  unfold decode down
  rw [← add_div]
  exact (le_div_iff₀ pos).mpr (Nat.lt_floor_add_one _).le

lemma unit (hp : ∀ i, 0<p i) (d : ℕ) : E p (fun _ => 1/(d:ℝ)) = (one p/d)^2 := by
  unfold one
  rw [div_pow,Real.sq_sqrt (epos hp _)]
  unfold E
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  ring

theorem demand (hp : ∀ i, 0<p i) (hd : 0<d) {x : I → ℝ} (hx : ∀ i, 0≤x i)
    (ball : E p x ≤ 1) : E p (decode d (up d x)) ≤ (1+one p/d)^2 := by
  apply (emono hp (x:=decode d (up d x)) (y:=fun i => x i + 1/d) ?_).trans
  · exact etri hp zero_le_one (by unfold one;positivity) (by simpa) (unit hp d).le
  intro i
  exact ⟨by unfold decode;positivity,(upper hd hx i).2⟩

def net (q : J → ℝ) (d : ℕ) (l : ℝ) : Set (J → ℕ) :=
  {x | E q (decode d x) ≤ l^2}

lemma finite (hp : ∀ i, 0<p i) (hd : 0<d) (l : ℝ) : (net p d l).Finite := by
  let bound (i : I) := ⌊Real.sqrt (l^2*p i)*d⌋₊
  let all (v : ∀ i, Fin (bound i + 1)) : I → ℕ := fun i => (v i).val
  apply (Set.finite_range all).subset
  intro x hx
  have h (i) : x i ≤ bound i := by
    apply Nat.le_floor
    rw [← div_le_iff₀ (by positivity : (0:ℝ) < d)]
    apply Real.le_sqrt_of_sq_le
    rw [← div_le_iff₀ (hp i)]
    exact le_trans (show (decode d x i)^2 / p i ≤ E p (decode d x) from
      single_le_sum (f:=fun j => (decode d x j)^2/p j)
      (fun j _ => div_nonneg (sq_nonneg _) (hp j).le) (mem_univ i)) hx
  exact ⟨fun i => ⟨x i,Nat.lt_succ_of_le (h i)⟩,rfl⟩

theorem supply (hp : ∀ i, 0<p i) (hd : 0<d) (hl : 0≤l) {z : I → ℝ}
    (hz : ∀ i, 0≤z i) :
    ∃ n ∈ net p d l, (l - one p / d) * Real.sqrt (D p z) ≤ value (decode d n) z := by
  obtain ⟨x,hx,ball,best⟩ := optimizer hp hz hl
  let v := decode d (down d x)
  have low := lower hd hx
  refine ⟨down d x,(emono hp (x:=v) (y:=x)
    (fun i => ⟨by unfold v decode; positivity,(low i).1⟩)).trans ball,?_⟩
  let y := fun i => x i - v i
  have cost : E p y ≤ (one p / d)^2 := by
    rw [← unit hp d]
    apply emono hp
    intro i
    exact ⟨sub_nonneg.mpr (low i).1,sub_le_iff_le_add'.mpr (low i).2⟩
  have h := dual hp (by unfold one;positivity) cost z
  have eq : value y z = value x z - value v z := by
    unfold value y
    simp only [sub_mul,sum_sub_distrib]
  rw [eq,best] at h
  change _ ≤ value v z
  linarith

end AtgCheck.Widths
