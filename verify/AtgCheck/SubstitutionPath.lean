import AtgCheck.SubstitutionRates

/-! A fixed output, setting and assignment to the free cut ends.
Only the actual multiplicity contributes to the cost of a template.
Every motif may have its own positive real charge for the cutoffs. -/
noncomputable section
namespace AtgCheck.Substitution
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Templates Templates.Batch Paper
open scoped Classical


structure Path (p : Parameters) where
  I : Type
  [finite : Fintype I]
  w : I → ℕ
  fee : I → ℝ
  j : ℤ
  demand : I → ℚ
  z : I → ℚ
  G : I → ℚ
  l : I → ℚ
  pw (i) : 0 < w i
  positive (i) : 0 < fee i
  cap (i) : fee i ≤ p.q
  mass : (∑ i, w i : ℕ) ≤ p.mass
  integral (i) : Coeff 0 (demand i)
  row (i) : Entry p.lowRate p.highRate p.M (w i) (demand i) (z i) (G i) (l i)

attribute [instance] Path.finite
variable {p : Parameters}
namespace Path
variable (t : Path p)

def fits (f : t.I → Bool) := (∑ i, if f i then t.fee i * t.w i else 0) ≤ p.δ*p.U
def exactValue := (2:ℚ)^t.j * ∏ i, t.demand i
def inside := p.bottom ≤ t.j ∧ t.j < p.z
def kept := if t.inside then
  (2:ℚ)^t.j * retained t.z t.G t.l t.fits t.fits else 0

lemma charge {f : t.I → Bool} (h : ¬ t.fits f) : p.δ*p.U < p.q * weight t.w f := by
  apply (lt_of_not_ge h).trans_le
  rw [Batch.weight,Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases e : f i
  · simp only [e,if_true]
    exact mul_le_mul_of_nonneg_right (t.cap i) (Nat.cast_nonneg _)
  simp [e]

lemma count : Fintype.card t.I ≤ p.mass := by
  have h := Finset.sum_le_sum (s := Finset.univ) (f := fun _ => 1)
    (g := t.w) (fun i _ => t.pw i)
  exact (by simpa using h : Fintype.card t.I ≤ ∑ i, t.w i).trans t.mass

lemma low : |rejectedLow t.z t.G t.l t.fits| ≤ (2:ℚ)^((2:ℤ)*p.mass-p.dL) :=
  boundLow t.row t.count t.fits p.dL fun _ h =>
    p.enough (by have := p.positive; positivity) (t.charge h)

lemma high : Ent ((p.dH:ℤ)-↑((p.lowRate+p.M)*p.mass))
    (rejectedHigh t.z t.G t.l t.fits t.fits) :=
  boundHigh t.row t.integral t.mass t.fits t.fits p.dH fun _ h =>
    p.enough (by unfold Parameters.highBase; have := p.positive; positivity) (t.charge h)

lemma split : ∏ i, t.demand i =
    retained t.z t.G t.l t.fits t.fits + rejectedHigh t.z t.G t.l t.fits t.fits +
      rejectedLow t.z t.G t.l t.fits := by
  simp_rw [fun i => (t.row i).identity]
  exact decompose _ _ _ _ _


/-- Below the window the entire demand goes to the norm error.
Above it the entire demand goes to the divisible error. -/
theorem tails :
    ∃ g l : ℚ, t.exactValue = t.kept + g + l ∧ Ent p.z g ∧
      |l| ≤ (2:ℚ)^(-(p.z:ℤ) - p.bits) := by
  have original := Coeff.prod_zero t.integral
  have whole := Ent.whole original.whole
  by_cases hi : (p.z:ℤ) ≤ t.j
  · have out : ¬t.inside := fun h => (not_lt.mpr hi) h.2
    refine ⟨t.exactValue,0,by simp [kept,out],?_,by rw [abs_zero]; positivity⟩
    exact ((Ent.power (e := t.j)).mul whole).mono (by omega)
  by_cases lo : t.j < p.bottom
  · have out : ¬t.inside := fun h => (not_le.mpr lo) h.1
    refine ⟨0,t.exactValue,by simp [kept,out],Ent.zero,?_⟩
    rw [exactValue,abs_mul,abs_of_pos (by positivity : (0:ℚ) < 2^t.j)]
    have le : |∏ i, t.demand i| ≤ 1 := by simpa using original.bound
    exact (mul_le_of_le_one_right (by positivity) le).trans (pow2_zmono (p.below lo))
  have inside' : t.inside := ⟨le_of_not_gt lo,lt_of_not_ge hi⟩
  refine ⟨(2:ℚ)^t.j * rejectedHigh t.z t.G t.l t.fits t.fits,
    (2:ℚ)^t.j * rejectedLow t.z t.G t.l t.fits,?_,?_,?_⟩
  · rw [exactValue,t.split,mul_add,mul_add,kept,if_pos inside']
  · exact (Ent.power.mul t.high).mono (p.high inside'.1)
  rw [abs_mul,abs_of_pos (by positivity : (0:ℚ) < 2^t.j)]
  refine (mul_le_mul_of_nonneg_left t.low (by positivity)).trans ?_
  rw [← zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)]
  exact pow2_zmono (p.low inside'.2)

end Path
end AtgCheck.Substitution
