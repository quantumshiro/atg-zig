import AtgCheck.S16HeightBound

/-! Joint height of the coefficient family after multiplying,
clearing denominators and reducing by the chart equation. -/
noncomputable section
namespace AtgCheck.Transfer.Chart
open OAI.NumberTheory.Transcendence Arith Multiplier Interpolation Finset Module NumberField
open scoped Classical NumberField
variable {K₀ K F I : Type} [Field K₀] [Field K] [Field F]
variable {n m b h W D t l : ℕ}

variable [NumberField K₀] [NumberField K] [Fintype I]
    (C : Rules K₀ n m b h W) (τ : K₀ →+* K)

omit [NumberField K₀] in
lemma walk_bound (w : Pattern m l) (u : Fin l → Fin h) (k : Nodes b) (v : Place K) :
    v.abv (τ (walk C l w u k).coeff) ≤ Height.maximum (τ ∘ C.constants) v ^ l := by
  induction l generalizing k with
  | zero => simp [walk]
  | succ l ih =>
    rw [walk,pow_succ']
    simp only [map_mul]
    exact mul_le_mul (Height.at_place (τ ∘ C.constants) v (w 0,k,u 0)) (ih _ _ _)
      (v.abv.nonneg _) (Height.pos ..).le

omit [NumberField K₀] in
theorem raw_bound (f : Family I K m D) (r : Paths m D t h) (i : Entries I t) (v : Place K) :
    v.abv (raw C τ f r i) ≤ Height.maximum f v ^ t * Height.maximum (τ ∘ C.constants) v ^ (t*D) := by
  rw [raw,map_mul,map_prod]
  apply mul_le_mul _ (walk_bound C τ _ _ _ v) (v.abv.nonneg _)
    (pow_nonneg (Height.pos ..).le _)
  exact (prod_le_prod (fun _ _ => v.abv.nonneg _)
    (fun j _ => Height.at_place f v (i j,r.1 j))).trans_eq (by simp)

lemma paths [NeZero h] (m D t : ℕ) :
    Real.logb 2 (Fintype.card (Paths m D t h)) =
      (t:ℝ)*D*(Real.logb 2 (m+1)+Real.logb 2 h) := by
  have hp : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)
  simp only [Paths,Pattern,Letter,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_option,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_pow,Real.logb_pow]
  push_cast
  ring

def fee := Height.size C.constants + (Real.logb 2 (m+1) + Real.logb 2 h)

lemma fee_nonneg [NeZero h] : 0 ≤ fee C := by
  unfold fee
  exact add_nonneg ((Height.debt_nonneg _).trans (Height.debt_le _))
    (add_nonneg (Real.logb_nonneg (by norm_num) (by simp))
      (Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h))))

theorem coefficient_size [NeZero h] (f : Family I K m D) (t : ℕ) :
    Height.size (coefficients C τ f t) ≤ t*Height.size f + t*D*fee C := by
  let z (i : Columns n b (t*D*W) × Entries I t) (r : Paths m D t h) :=
    if i.1 = column C r then raw C τ f r i.2 else 0
  have le (v : Place K) (i r) :
      v.abv (z i r) ≤ Height.maximum f v ^ t * Height.maximum (τ ∘ C.constants) v ^ (t*D) := by
    unfold z
    split
    · exact raw_bound _ _ _ _ _ _
    rw [map_zero]
    exact mul_nonneg (pow_nonneg (Height.pos ..).le _) (pow_nonneg (Height.pos ..).le _)
  apply (Height.size_bound (c:=coefficients C τ f t) (fun i => rfl) le).trans
  rw [paths,Nat.cast_mul,fee]
  linarith only [mul_le_mul_of_nonneg_left (Height.size_map C.constants τ)
    (by positivity : 0 ≤ (t:ℝ)*D)]

end AtgCheck.Transfer.Chart
