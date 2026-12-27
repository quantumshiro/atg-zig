import AtgCheck.TagRouteData

/-! The descending rational mesh. Its left-endpoint charges telescope against the exact integral of j. This avoids a Riemann error at the cutoff. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Settings
open Tests
variable [NeZero l] {P : Params} {D : Settings} {A : Layout P.M n N k l}

variable {p : Ledger (Item n N k)}

def cooling (D : Settings) : Phase (Item n N k) :=
  ⟨1,D.stop-1,0,1,0⟩

def whenAt (D : Settings) (j : ℕ) := 1 + (j:ℝ)/D.m*(D.stop-1)

def limit (D : Settings) (P : Params) (j : ℕ) :=
  (1-D.stop)*(P.j (D.whenAt j)+1/2)

lemma when_bound (D : Settings) {j : ℕ} (hj : j ≤ D.m) :
    D.stop ≤ D.whenAt j ∧ D.whenAt j ≤ 1 := by
  have e : (j:ℝ)/D.m ≤ 1 := by
    by_cases z : D.m = 0
    · simp [z]
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast hj)
  have a : 0 ≤ (j:ℝ)/D.m := by positivity
  unfold whenAt
  constructor <;> nlinarith [D.unit]

lemma cooling_fits (D : Settings) :
    (D.cooling (n:=n) (N:=N) (k:=k)).Fits D.m D.w D.H (D.stop/2) := by
  refine ⟨by simp [cooling],by simp [cooling],fun _ => Nat.zero_le _,?_,?_⟩
  · change |D.stop-1| ≤ 1
    exact abs_le.mpr ⟨by linarith [D.pos],by linarith [D.unit]⟩
  intro j hj
  exact ⟨(half_le_self D.pos.le).trans (D.when_bound hj).1,(D.when_bound hj).2⟩

lemma when_step (D : Settings) (j : ℕ) :
    D.whenAt j - D.whenAt (j+1) = 1/(D.m:ℝ)*(1-D.stop) := by
  rw [whenAt,whenAt,Nat.cast_add,Nat.cast_one]
  ring

lemma pay (D : Settings) (P : Params) {j : ℕ} (hj : j < D.m) :
    D.limit P j/D.m ≤
      (-Penalty.earned P (D.whenAt (j+1))) - (-Penalty.earned P (D.whenAt j)) +
      (1/(D.m:ℝ))/2 := by
  have p := D.pos.trans_le (D.when_bound (show j+1 ≤ D.m from hj)).1
  have l := Penalty.pays P p.le (show D.whenAt (j+1) ≤ D.whenAt j by
    rw [← sub_nonneg,when_step]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr D.unit))
  rw [when_step] at l
  rw [limit,div_eq_mul_one_div]
  linarith only [l,mul_nonneg (show 0 ≤ 1/(D.m:ℝ) by positivity) D.pos.le]

lemma Good.total_pay (h : D.Good A) :
    (∑ j ∈ range D.m, D.limit P j)/D.m ≤ 3/2 := by
  have a := sum_le_sum (s:=range D.m) fun j hj => D.pay P (mem_range.mp hj)
  have z : D.whenAt 0 = 1 := by simp [whenAt]
  have m : (D.m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.mesh.steps.ne'
  have b : D.whenAt D.m = D.stop := by simp [whenAt,div_self m]
  rw [← sum_div,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    sum_range_sub (fun j => -Penalty.earned P (D.whenAt j)),z,b] at a
  have e : (D.m:ℝ)*(1/(D.m:ℝ)/2) = 1/2 := by field_simp
  linarith only [a,e,h.integral,Penalty.nn P D.pos.le]

lemma Good.pay_nonnegative (D : Settings) (P : Params) {j : ℕ} (hj : j < D.m) :
    0 ≤ D.limit P j :=
  mul_nonneg (sub_nonneg.mpr D.unit) (add_nonneg
    (Penalty.pos P _ (D.pos.trans_le (D.when_bound hj.le).1)).le (by norm_num))

end Settings

end AtgCheck.TagRoute
