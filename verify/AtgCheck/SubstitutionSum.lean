import AtgCheck.SubstitutionPath

/-! A path coefficient is an arbitrary integer. The estimate can
therefore be applied before or after grouping signed paths. -/
noncomputable section
namespace AtgCheck.Substitution
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Templates Templates.Batch Paper
open scoped Classical

variable {p : Parameters} {J : Type} [Fintype J] (t : J → Path p) (a : J → ℤ)

def contract (v : Path p → ℚ) := ∑ i, (a i:ℚ) * v (t i)

theorem total (h : (∑ i, |(a i : ℚ)|) ≤ 2^p.bits) :
    ∃ g l : ℚ, contract t a Path.exactValue = contract t a Path.kept + g + l ∧
      Ent p.z g ∧ |l| ≤ (2:ℚ)^(-(p.z:ℤ)) := by
  choose g l eq high small using fun i => (t i).tails
  refine ⟨∑ i, (a i:ℚ)*g i,∑ i, (a i:ℚ)*l i,?_,?_,?_⟩
  · rw [contract,contract,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [eq i,mul_add,mul_add]
  · apply Ent.sum
    intro i
    exact ((Ent.int (a i)).mul (high i)).mono (by omega)
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simp only [abs_mul]
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (small i) (abs_nonneg (a i:ℚ))).trans ?_
  rw [← Finset.sum_mul]
  apply (mul_le_mul_of_nonneg_right h (by positivity : (0:ℚ) ≤ 2^(-(p.z:ℤ)-p.bits))).trans_eq
  rw [← zpow_natCast,← zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)]
  congr 1
  omega

lemma exact_level (h : (∑ i, |(a i : ℚ)|) ≤ 2^p.bits) :
    Near p.z (contract t a Path.exactValue) (contract t a Path.kept) := by
  obtain ⟨g,l,e,⟨d,hd⟩,hl⟩ := total t a h
  refine ⟨d,?_⟩
  rw [zpow_natCast] at hd
  rw [e,← hd,show ∀ x : ℚ, x+g+l-x-g = l by intro;ring]
  exact hl

/-- Lemma 9.2 for a fixed output, under the stated path budget. -/
theorem substitution (h : (∑ i, |(a i : ℝ)|) ≤ 2^(p.b*p.U)) :
    Near p.z (contract t a Path.exactValue) (contract t a Path.kept) := by
  apply exact_level
  have le := h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (Nat.le_ceil (p.b*p.U)))
  rw [Real.rpow_natCast] at le
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact le

end AtgCheck.Substitution
