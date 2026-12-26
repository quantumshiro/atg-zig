import AtgCheck.AppNormal

/-! A sublinear majorant on the whole sphere. We may add a common
zonotope to the left of a support inequality and subtract its known
cost. This forces exact prices on *all* segments in any supporting
functional, avoiding a separate ball approximation argument. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable {A B C D : Family K R E} {s t : Finset (Pos E)}

open scoped RealInnerProductSpace
open MeasureTheory
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (p : Price K E)

def upperPrices (f : Profile E) : Set ℝ :=
  {z | ∃ (s t : Finset (Pos E)) (hs : s.Nonempty) (ht : Zonotope t),
    f + envelope ht.ne ≤ envelope hs ∧ z = scalar p s - scalar p t}

def majorCost (f : Profile E) := sInf (upperPrices p f)

lemma upper_entry (hp : Conic p) (hs : s.Nonempty) {f : Profile E} (h : f ≤ envelope hs) :
    scalar p s ∈ upperPrices p f := by
  refine ⟨s,{0},hs,Zonotope.point 0,?_,by simp [scalar_point p hp]⟩
  simpa using h

variable [FiniteDimensional ℝ E] {f g : Profile E}

lemma upper_ne (hp : Conic p) (f : Profile E) : (upperPrices p f).Nonempty := by
  obtain ⟨s,h,e⟩ := finite_majorant f
  exact ⟨_,upper_entry p hp h e⟩

lemma upper_lower (hp : Conic p) (f : Profile E) : BddBelow (upperPrices p f) := by
  obtain ⟨u,hu,g⟩ := finite_majorant (-f)
  refine ⟨-scalar p u,?_⟩
  rintro _ ⟨s,t,hs,ht,h,rfl⟩
  have e : envelope ht.ne ≤ envelope (mink_ne hs hu) := by
    rw [envelope_mink]
    exact (le_neg_add_iff_add_le.mpr h).trans (by rw [add_comm]; exact add_le_add_right g _)
  linarith only [(support_mono p hp _ _ e).trans (scalar_mink_le p hp hs hu)]

lemma major_le (hp : Conic p) {z} (hz : z ∈ upperPrices p f) : majorCost p f ≤ z :=
  csInf_le (upper_lower p hp f) hz

lemma le_major (hp : Conic p) {z} (h : ∀ w ∈ upperPrices p f, z ≤ w) : z ≤ majorCost p f :=
  le_csInf (upper_ne p hp f) h

lemma major_subadd (hp : Conic p) (f g : Profile E) :
    majorCost p (f + g) ≤ majorCost p f + majorCost p g := by
  apply sub_le_iff_le_add'.mp
  refine le_major p hp ?_
  rintro _ ⟨s,t,hs,ht,h,rfl⟩
  rw [sub_le_iff_le_add,← sub_le_iff_le_add']
  refine le_major p hp ?_
  rintro _ ⟨a,b,ha,hb,e,rfl⟩
  have l : majorCost p (f+g) ≤ scalar p (mink a s) - scalar p (mink b t) := by
    refine major_le p hp ⟨mink a s,mink b t,mink_ne ha hs,hb.add ht,?_,rfl⟩
    rw [envelope_mink ha hs,envelope_mink hb.ne ht.ne,add_add_add_comm]
    exact add_le_add e h
  rw [scalar_add p hb.ne (common_zonotope p hp ht)] at l
  linarith only [l,scalar_mink_le p hp ha hs]

lemma major_scale_le (hp : Conic p) {c : ℝ} (hc : 0 < c) (f : Profile E) :
    majorCost p (c • f) ≤ c * majorCost p f := by
  apply (div_le_iff₀' hc).mp
  refine le_major p hp ?_
  rintro _ ⟨s,t,hs,ht,h,rfl⟩
  rw [div_le_iff₀' hc,mul_sub,← scalar_dilate p hp hs hc.le,← scalar_dilate p hp ht.ne hc.le]
  refine major_le p hp ⟨dilate c s,dilate c t,dilate_ne c hs,ht.dilate c,?_,rfl⟩
  rw [envelope_dilate ht.ne hc.le,envelope_dilate hs hc.le,← smul_add]
  exact smul_le_smul_of_nonneg_left h hc.le

lemma major_scale (hp : Conic p) (c : ℝ) (hc : 0 < c) (f : Profile E) :
    majorCost p (c • f) = c * majorCost p f := by
  have e := major_scale_le p hp (inv_pos.mpr hc) (c • f)
  rw [inv_smul_smul₀ hc.ne',le_inv_mul_iff₀ hc] at e
  exact le_antisymm (major_scale_le p hp hc f) e

lemma major_support (hp : Conic p) (hs : s.Nonempty) : majorCost p (envelope hs) = scalar p s := by
  refine le_antisymm (major_le p hp (upper_entry p hp hs le_rfl)) (le_major p hp ?_)
  rintro _ ⟨a,b,ha,hb,e,rfl⟩
  rw [le_sub_iff_add_le,← scalar_add p hs (common_zonotope p hp hb)]
  exact support_mono p hp (mink_ne hs hb.ne) ha (by rw [envelope_mink]; exact e)

lemma major_neg (hp : Conic p) (ht : Zonotope t) :
    majorCost p (-envelope ht.ne) ≤ -scalar p t := by
  refine major_le p hp ⟨{0},t,single 0,ht,?_,?_⟩
  · simp
  simp [scalar_point p hp]

lemma major_nonpos (hp : Conic p) (h : f ≤ 0) : majorCost p f ≤ 0 := by
  have t := major_le p hp (upper_entry p hp (single 0) (by simpa using h))
  simpa [scalar_point p hp] using t

end AtgCheck.Scored
