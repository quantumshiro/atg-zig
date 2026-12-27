import AtgCheck.RegularCompletion

/-! Deficits come from the numbers of occupied outgoing and
incoming arcs. Equal totals and the per-vertex test suffice for
adding zero-width arcs at a prescribed degree. -/
noncomputable section
namespace AtgCheck.Regular
open Finset
open scoped Classical

variable {n m d : ℕ} (u v : Fin n → ℕ)
def deficit (u : Fin n → ℕ) (d : ℕ) (i : Fin n) := d - u i

lemma total (h : ∑ i, u i = m) (a : ∀ i, u i ≤ d) :
    ∑ i, deficit u d i = n*d-m := by
  rw [← h]
  have r := sum_congr (s₁:=univ) (s₂:=univ) rfl
    (fun i _ => Nat.sub_add_cancel (a i))
  have e : (∑ i, deficit u d i) + (∑ i, u i) = n*d := by
    rw [← sum_add_distrib]
    simpa only [deficit,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using r
  omega

def Fits (m d : ℕ) :=
  ∀ i, u i ≤ d ∧ v i ≤ d ∧ deficit u d i + deficit v d i ≤ n*d-m

theorem upward (two : 2 ≤ n) (f : Fits u v m d) {D : ℕ} (larger : d ≤ D)
    (size : m ≤ n*d) : Fits u v m D := by
  intro i
  obtain ⟨x,y,z⟩ := f i
  have g := Nat.mul_le_mul_right (D-d) two
  rw [Nat.mul_sub n, Nat.mul_sub 2] at g
  have := Nat.mul_le_mul_left n larger
  unfold deficit at *
  omega

theorem extend (x : ∑ i, u i = m) (y : ∑ i, v i = m)
    (f : Fits u v m d) :
    ∃ e : Slot (deficit u d) ≃ Slot (deficit v d), ∀ p, p.1 ≠ (e p).1 :=
  (feasible _ _ (total u x (fun i => (f i).1))
    (total v y (fun i => (f i).2.1))).mpr (fun i => (f i).2.2)

/-- With at least three bases even degree m is large enough. A
two-base graph necessarily sends every occupied arc to the other
base, so each vertex already has total incidence m. -/
theorem sufficient (two : 2 ≤ n) (small : m ≤ d) (hu : ∀ i, u i ≤ m) (hv : ∀ i, v i ≤ m)
    (pair : n=2 → ∀ i, u i + v i = m) : Fits u v m d := by
  intro i
  refine ⟨(hu i).trans small,(hv i).trans small,?_⟩
  unfold deficit
  rcases two.eq_or_lt with h|h
  · have := pair h.symm i
    rw [← h]
    omega
  have g : 3*d ≤ n*d := Nat.mul_le_mul_right d h
  omega

/-- A change in empty slots only changes the degree factor. -/
theorem rescale (b l old fresh : ℕ) {A : Type} [Fintype A] (w : A → ℕ) :
    (b*l*old * ∑ j, w j ^ 2) * fresh =
      (b*l*fresh * ∑ j, w j ^ 2) * old := by ring

end AtgCheck.Regular
