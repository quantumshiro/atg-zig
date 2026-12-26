import AtgCheck.S16Covering

/-! Joint height in equation (16.5). Taking a maximum before adding
place contributions charges repeated denominators just once. -/
noncomputable section
namespace AtgCheck.Transfer
open NumberField Module OAI.NumberTheory.Transcendence Arith Filter Finset
open scoped NumberField Classical ComplexConjugate
variable {K I : Type} [Field K] [NumberField K] [Fintype I]

namespace Height

def augmented (x : I → K) := insert (1:K) (univ.image x)

def maximum (x : I → K) (v : Place K) : ℝ :=
  (augmented x).sup' (by simp [augmented]) v.abv

theorem exists_max (x : I → K) (v : Place K) :
    ∃ z ∈ augmented x, v.abv z = maximum x v := by
  obtain ⟨z,hz,e⟩ := exists_mem_eq_sup' (show (augmented x).Nonempty by simp [augmented]) v.abv
  exact ⟨z,hz,e.symm⟩

theorem one (x : I → K) (v : Place K) : 1 ≤ maximum x v := by
  simpa only [map_one,maximum] using (le_sup' v.abv (show (1:K) ∈ augmented x by simp [augmented]))

theorem at_place (x : I → K) (v : Place K) (i : I) : v.abv (x i) ≤ maximum x v :=
  le_sup' v.abv (by simp [augmented])

def bitsAt (x : I → K) (v : Place K) := Real.logb 2 (maximum x v)

theorem pos (x : I → K) (v : Place K) : 0 < maximum x v :=
  zero_lt_one.trans_le (one x v)

theorem nonneg (x : I → K) (v : Place K) : 0 ≤ bitsAt x v :=
  Real.logb_nonneg (by norm_num) (one x v)

theorem exp (x : I → K) (v : Place K) : (2:ℝ)^bitsAt x v = maximum x v :=
  Real.rpow_logb (by norm_num) (by norm_num) (pos x v)

def infinity (x : I → K) :=
  univ.sup' (show (univ : Finset (InfinitePlace K)).Nonempty from univ_nonempty)
    (fun w => bitsAt x (.inf w))

theorem ordinary (x : I → K) : ∀ᶠ v : FinPlace K in cofinite,
    bitsAt x (.fin v) = 0 ∧ v.abv 2 = 1 := by
  have h : ∀ᶠ v : Place K in cofinite, ∀ i, v.abv (x i) ≤ 1 :=
    eventually_all.mpr (fun i => Place.eventually_le_one (x i))
  filter_upwards [Place.eventually_iff_fin.mp h,
    Place.eventually_iff_fin.mp (Place.eventually_one (by norm_num : (2:K) ≠ 0))] with v hv ht
  have m : maximum x (.fin v) ≤ 1 := by
    obtain ⟨z,hz,eq⟩ := exists_max x (.fin v)
    rw [← eq]
    rcases mem_insert.mp hz with rfl|h
    · exact (map_one _).le
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact hv i
  exact ⟨by rw [bitsAt,le_antisymm m (one ..),Real.logb_one],ht⟩

def support (x : I → K) := (eventually_cofinite.mp (ordinary x)).toFinset

theorem outside (x : I → K) (v : FinPlace K) (hv : v ∉ support x) :
    bitsAt x (.fin v) = 0 ∧ v.abv 2 = 1 := by
  simpa [support] using hv

def debt (x : I → K) : ℝ :=
  ∑ v ∈ support x, (Place.fin v).weight * bitsAt x (.fin v)

def size (x : I → K) := infinity x + debt x

theorem debt_sum (x : I → K) {S : Finset (FinPlace K)} (hs : support x ⊆ S) :
    debt x = ∑ v ∈ S, (Place.fin v).weight * bitsAt x (.fin v) :=
  sum_subset hs fun v _ hv => by rw [(outside x v hv).1,mul_zero]

theorem debt_nonneg (x : I → K) : 0 ≤ debt x := sum_nonneg fun _ _ =>
  mul_nonneg (Place.weight_pos _).le (nonneg ..)

theorem infinity_le (x : I → K) : infinity x ≤ size x :=
  le_add_of_nonneg_right (debt_nonneg x)

theorem to_infinity (x : I → K) (w : InfinitePlace K) : bitsAt x (.inf w) ≤ infinity x :=
  le_sup' (fun u => bitsAt x (.inf u)) (mem_univ w)

theorem debt_le (x : I → K) : debt x ≤ size x :=
  le_add_of_nonneg_left ((nonneg _ _).trans (to_infinity x Classical.ofNonempty))

theorem arch {x : I → K} {H : ℝ} (hx : size x ≤ H)
    (σ : K →+* ℂ) (i : I) : ‖σ (x i)‖ ≤ (2:ℝ)^H := by
  let w := InfinitePlace.mk σ
  have e : bitsAt x (.inf w) ≤ H := (to_infinity x w).trans ((infinity_le _).trans hx)
  exact (at_place x (.inf w) i).trans ((exp x (.inf w)).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) e))

end Height
end AtgCheck.Transfer
