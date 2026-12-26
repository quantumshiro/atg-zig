import AtgCheck.AppSpread

/-! Lemma B.4 for a common segment. Telescoping uses only the two
end translates, so it holds already on finite vertex sets. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable {A B C D : Family K R E} {s t : Finset (Pos E)}

variable (p : Price K E)

lemma pair (x y : Pos E) : scalar p {x,y} = Φ (ones K Bool) p (two x y) := by
  have e : univ.image (two x y) = {x,y} := by
    ext q
    simp [or_comm]
  exact e ▸ scalar_present p (two x y)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma scalar_shift (hp : p.d = dist) (x y z : Pos E) :
    scalar p {x+z,y+z} = scalar p {x,y} + z.2 := by
  rw [pair,pair,show two (x+z) (y+z) = fun i => two x y i + z by funext i; cases i <;> rfl,
    shift _ _ _ (ones_span K Bool) hp]
  simp

lemma scalar_scale (hp : Conic p) (x y : Pos E) {a : ℝ} (ha : 0 ≤ a) :
    scalar p {a • x,a • y} = a * scalar p {x,y} := by
  rw [pair,pair,show two (a • x) (a • y) = fun i => a • two x y i by funext i; cases i <;> rfl]
  exact scale _ _ _ (ones_span _ _) hp ha

variable [Fintype R] [LinearOrder R]

def gain (A : Family K R E) (y : Pos E) := cost p (A ∪ translate A y) - cost p A

omit [NormedSpace ℝ E] in
lemma gain_zero (A : Family K R E) : gain p A 0 = 0 := by simp [gain,translate_zero]

lemma gain_add (h : full A) (hp : p.d = dist) (x y : Pos E) :
    gain p A (x+y) ≤ gain p A x + gain p A y := by
  have g := diminishing p (h.translate x) (show translate A x ⊆ A ∪ translate A x
    from subset_union_right) (translate A (x+y))
  have e : translate A x ∪ translate A (x+y) = translate (A ∪ translate A y) x := by
    rw [translate_union,translate_add,add_comm y x]
  rw [e,translate_cost _ h hp,translate_cost _ (h.mono subset_union_left) hp] at g
  have a := cost_mono p (show full (A ∪ translate A (x+y)) from h.mono subset_union_left)
    (show A ∪ translate A (x+y) ⊆ (A ∪ translate A x) ∪ translate A (x+y)
      from union_subset_union subset_union_left (Subset.refl _))
  unfold gain
  linarith only [g,a]

lemma gain_mul (h : full A) (hp : p.d = dist) (y : Pos E) (m : ℕ) :
    gain p A (m • y) ≤ (m:ℝ) * gain p A y := by
  induction m with
  | zero => simp [gain_zero]
  | succ m ih =>
    rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
    exact (gain_add p h hp _ _).trans (add_le_add_left ih _)

theorem gain_eq (h : full A) (hp : Conic p) (y : Pos E) :
    gain p A y = Fintype.card R * scalar p {0,y} := by
  have bound (z : Pos E) := spread_bounds p h hp (show ({0,z} : Finset (Pos E)).Nonempty by simp)
  apply le_antisymm
  · have t := (bound y).1
    rw [spread_pair] at t
    unfold gain
    linarith
  by_contra! bad
  let d := Fintype.card R * scalar p {0,y} - gain p A y
  have hd : 0 < d := sub_pos.mpr bad
  obtain ⟨m,hm⟩ := exists_nat_gt ((cost p A + cost p (mirror A))/d)
  have g := (bound (m • y)).2
  have u : scalar p {0,m • y} = (m:ℝ) * scalar p {0,y} := by
    have t := scalar_scale p hp 0 y (show 0 ≤ (m:ℝ) by positivity)
    rw [smul_zero,Nat.cast_smul_eq_nsmul] at t
    exact t
  rw [spread_pair,u] at g
  have f := gain_mul p h hp.dist_eq y m
  unfold gain at f
  have l := (div_lt_iff₀ hd).mp hm
  unfold d gain at l
  linarith only [l,g,f]

theorem common_segment (h : full A) (hp : Conic p) (x y : Pos E) :
    cost p (spread A {x,y}) = cost p A + Fintype.card R * scalar p {x,y} := by
  let z := y - x
  have u : z + x = y := sub_add_cancel _ _
  have e : spread A {x,y} = translate (A ∪ translate A z) x := by
    rw [translate_union,translate_add,u]
    ext q; simp [spread,translate]
  have g := gain_eq p h hp z
  have t := scalar_shift p hp.dist_eq 0 z x
  rw [zero_add,u] at t
  rw [e,translate_cost _ (h.mono subset_union_left) hp.dist_eq]
  unfold gain at g
  rw [t,mul_add]
  linarith only [g]

end AtgCheck.Scored
