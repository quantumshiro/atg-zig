import AtgCheck.RetainedDigits
import AtgCheck.SubstitutionSum

/-! Linear exponent bound for each selected term of Lemma 9.2. -/
noncomputable section
namespace AtgCheck.Substitution
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Templates Templates.Batch Paper
open scoped Classical

variable {p : Parameters}

def Parameters.slope (p : Parameters) := (p.lowRate + p.highRate + p.M : ℕ)
def Parameters.constant (p : Parameters) := 2*p.b+2+p.slope*p.b

def Letters (p : Parameters) (m : ℕ) (z G l : ℚ) :=
  let v := (p.slope:ℝ) * m
  SeriesAt v z ∧ SeriesAt v G ∧ SeriesAt v l

variable {S X : Type} [Fintype S] {L : Layout S X} {z G l g : X → ℚ}
    {q m : ℕ} {A : Set (Obj ℚ S)} {b : ℝ}

lemma simple {lo hi : ℤ} {limit : ℕ} {y : X → ℚ}
    (s : Series L lo hi limit y) {v : ℕ} (ll : -(v:ℤ) ≤ lo) (lu : hi ≤ v) (x : X) :
    SeriesAt v (y x) := by
  obtain ⟨J,fin,w,d,_,c,r,h⟩ := s
  have whole (j) : ∃ k : ℤ, w j x = k := by
    obtain ⟨f,_,hc,he⟩ := c j
    rw [he]
    exact (Coeff.prod_zero fun i => hc i x).whole
  choose k hk using whole
  refine ⟨J,fin,k,d,?_,?_⟩
  · intro i
    have bound : |d i| ≤ (v:ℤ) := abs_le.mpr ⟨ll.trans (r i).1,(r i).2.trans lu⟩
    exact_mod_cast bound
  simp_rw [h,hk]

lemma from_template
    (h : Valid L g A q m (p.M*m) (p.lowRate*m) (p.highRate*m) b z G l)
    (x : X) : Letters p m (z x) (G x) (l x) := by
  unfold Letters
  rw [← Nat.cast_mul]
  have eq : p.slope*m = p.lowRate*m+p.highRate*m+p.M*m := by
    unfold Parameters.slope
    ring
  refine ⟨?_,simple h.high_digits (by omega) (by omega) x,
    simple h.low_digits (by omega) (by omega) x⟩
  obtain ⟨J,fin,w,d,_,c,r,s⟩ := h.ordinary
  choose k hk using fun i => ((c i).bound x).whole
  refine ⟨J,fin,k,d,?_,?_⟩
  · intro i
    have bound : |d i| ≤ (↑(p.slope*m) : ℤ) := by
      have := r i
      rw [abs_le]; omega
    exact_mod_cast bound
  simp_rw [s,hk]

variable (t : Path p)

theorem exponent (bound : ∀ i, Letters p (t.w i) (t.z i) (t.G i) (t.l i)) :
    SeriesAt (p.constant*p.U) t.kept := by
  unfold Path.kept
  split
  · rename_i h
    have large := Int.ceil_le.mp h.1
    have small : (t.j:ℝ) < p.z := by exact_mod_cast h.2
    have j : |(t.j:ℝ)| ≤ (2*p.b+2)*p.U :=
      abs_le.mpr ⟨by linarith only [large,p.level],by linarith only [small,p.level,p.u,p.volume]⟩
    have size : (∑ i, (t.w i:ℝ)) ≤ p.b*p.U := by
      rw [← Nat.cast_sum]
      exact (Nat.cast_le.mpr t.mass).trans (Nat.floor_le p.volume.le)
    have total : (2*p.b+2)*p.U + (∑ i, (p.slope:ℝ)*t.w i) ≤ p.constant*p.U := by
      rw [← Finset.mul_sum,Parameters.constant]
      linarith only [mul_le_mul_of_nonneg_left size (Nat.cast_nonneg (α := ℝ) p.slope)]
    apply SeriesAt.mono _ total
    apply SeriesAt.shift _ j
    apply SeriesAt.sum
    intro f
    split
    · apply SeriesAt.sum
      intro g
      split
      · apply SeriesAt.prod (w := fun i => (p.slope:ℝ)*t.w i)
        intro i
        unfold Batch.inner
        obtain ⟨z',g',l'⟩ := bound i
        split <;> split <;> first | exact z' | exact g' | exact l' | exact SeriesAt.zero _
      exact SeriesAt.zero _
    exact SeriesAt.zero _
  exact SeriesAt.zero _

end AtgCheck.Substitution
