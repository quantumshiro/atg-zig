import AtgCheck.S16Pattern

/-! Exact conversion from ordinary multivariate polynomials.
The maximum absolute value of the augmented coefficient tuple is
unchanged at every place. -/
noncomputable section
namespace AtgCheck.Transfer.Chart
open OAI.NumberTheory.Transcendence Arith Multiplier Interpolation Finset Module NumberField
open scoped Classical NumberField
variable {K₀ K F I : Type} [Field K₀] [Field K] [Field F]
variable {n m b h W D t l : ℕ}


abbrev Polys (I K : Type) [CommRing K] (m : ℕ) := I → MvPolynomial (Fin m) K

def encode (f : Polys I K m) (D : ℕ) : Family I K m D :=
  fun p => if code D (content p.2) = p.2 then (f p.1).coeff (content p.2) else 0

theorem supported (f : Polys I K m) (deg : ∀ i, (f i).totalDegree ≤ D) (i : I)
    {e : Fin m →₀ ℕ} (he : e ∈ (f i).support) : content (code D e) = e :=
  code_ok ((MvPolynomial.le_totalDegree he).trans (deg i))

theorem eval_encode (f : Polys I K m) (deg : ∀ i, (f i).totalDegree ≤ D) (σ : K →+* F)
    (x : Fin m → F) (i : I) :
    evaluate σ x (encode f D) i = MvPolynomial.eval₂ σ x (f i) := by
  have inj : Set.InjOn (code D) (↑(f i).support : Set (Fin m →₀ ℕ)) :=
    fun e he a ha eq => (supported f deg i he).symm.trans
      ((congrArg content eq).trans (supported f deg i ha))
  rw [evaluate,←sum_subset (subset_univ ((f i).support.image (code D))) ?_,sum_image inj,
    MvPolynomial.eval₂_eq]
  · exact sum_congr rfl fun e he => by
      rw [encode,←content_eval]
      simp only [supported f deg i he,↓reduceIte]
      rfl
  intro w _ miss
  have e : encode f D (i,w) = 0 := by
    rw [encode]
    split
    · rename_i h
      by_contra hn
      exact miss (mem_image.mpr ⟨_,MvPolynomial.mem_support_iff.mpr hn,h⟩)
    rfl
  rw [e,map_zero,zero_mul]

abbrev Source (f : Polys I K m) := (i : I) × ↥(f i).support

def entries (f : Polys I K m) (j : Source f) := (f j.1).coeff j.2.val

variable [Fintype I] [NumberField K]

theorem maximum_encode (f : Polys I K m) (deg : ∀ i, (f i).totalDegree ≤ D) (v : Place K) :
    Height.maximum (encode f D) v = Height.maximum (entries f) v := by
  apply le_antisymm
  · apply Height.sup (Height.one ..)
    intro p
    by_cases h : encode f D p = 0
    · rw [h,map_zero];exact (Height.pos ..).le
    unfold encode at h ⊢
    split
    · rename_i he
      rw [if_pos he] at h
      exact Height.at_place (entries f) v ⟨p.1,⟨_,MvPolynomial.mem_support_iff.mpr h⟩⟩
    exact (h (if_neg (by assumption))).elim
  apply Height.sup (Height.one ..)
  intro p
  have a := Height.at_place (encode f D) v (p.1,code D p.2.val)
  simpa [encode,supported f deg _ p.2.property,entries] using a

theorem size_encode (f : Polys I K m) (deg : ∀ i, (f i).totalDegree ≤ D) :
    Height.size (encode f D) = Height.size (entries f) := by
  rw [Height.size,Height.size,←Height.account,←Height.account,Height.infinity,Height.infinity]
  have e (v : Place K) : Height.part (encode f D) v = Height.part (entries f) v := by
    cases v <;> simp only [Height.part,Height.bitsAt,maximum_encode f deg]
  simp only [e,Height.bitsAt,maximum_encode f deg]

end AtgCheck.Transfer.Chart
