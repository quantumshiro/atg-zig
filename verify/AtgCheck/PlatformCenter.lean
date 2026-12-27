import AtgCheck.PlatformRails

/-! A pair of unit endpoints per axis. Bring both bits to the origin,
where a path witness and a copy of the exterior index are stored.
The equality wires force that copy to match the actual input. -/
noncomputable section
namespace AtgCheck.TagRoute.Call.Center
open OAI.NumberTheory.Transcendence Tensor TensorRate TensorRate.Copy
open OAI.NumberTheory.HeckeWeil.Flats
open StageDescent Finset
open scoped Classical

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {E k : ℕ} (v : Fin E → F)

abbrev Point (E : ℕ) := Fin E → Fin 2 → Fin 2

def frame : Bundle F where
  J := Fin E
  P _ := Fin 2
  A _ := Fin 2
  loc j p := if p = 0 then -v j else v j

theorem opposite (unit : ∀ j, ‖v j‖ = 1) : Opposite F (frame v) := by
  constructor
  · intro j
    refine ⟨by simp [frame],by simp [frame],?_⟩
    have ne : -v j ≠ v j := by
      intro h
      have eq : (2:ℝ) • v j = 0 := by rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp h
      have hv := unit j
      rw [(smul_eq_zero.mp eq).resolve_left (by norm_num),norm_zero] at hv
      norm_num at hv
    change Function.Injective (fun p : Fin 2 => if p = 0 then -v j else v j)
    intro p t
    fin_cases p <;> fin_cases t <;> simp [ne,Ne.symm ne]
  intro j
  refine ⟨v j,unit j,?_⟩
  ext x
  rw [Bundle.ends,mem_image,mem_insert,mem_singleton]
  simp only [mem_univ,true_and]
  change (∃ p : Fin 2, (if p = 0 then -v j else v j) = x) ↔ _
  simp [Fin.exists_fin_two,eq_comm]

theorem card : Fintype.card (Point E) = 2^(2*E) := by
  simp [Point,pow_mul]

def splice (g : Geometry) (E : ℕ) : Splice g E where
  q := (2*g.η)⁻¹
  pos := by have := g.pos; positivity
  rail _ := {
    events := []
    order := by
      have h := mul_pos g.pos_scale (inv_pos.mpr (mul_pos two_pos g.pos))
      exact (neg_nonpos.mpr h.le).trans h.le
    start := 0
    stop := 0
    transverseSq := 0
    first := by have := g.pos; exact neg_nonpos.mpr (by positivity)
    last := by have := g.pos; positivity
    offAxis := mul_nonneg g.nonneg (sq_nonneg _) }

theorem credit (g : Geometry) {U : ℕ} (h : E ≤ U) :
    g.η*(splice g E).q*E ≤ U/(2*(1:ℝ)) := by
  simp only [splice,mul_one]
  have := g.pos
  rw [show g.η * (2*g.η)⁻¹ = 1/2 by field_simp]
  linarith only [show (E:ℝ) ≤ U by exact_mod_cast h]

variable {I : Type} [Fintype I] (g : Geometry)

def ends (e : Fin E × Fin 2) : F × F :=
  ((g.L₀*(splice g E).q) • (frame v).loc e.1 e.2,0)

theorem bill (unit : ∀ j, ‖v j‖ = 1) (j : Fin E) :
    ∑ e ∈ univ.filter (fun e : Fin E × Fin 2 => e.1 = j),
      dist (ends v g e).1 (ends v g e).2 ≤ ((splice g E).rail j).length := by
  have h := (mul_pos g.pos_scale (splice g E).pos).le
  have len (x : Fin E × Fin 2) :
      dist (ends v g x).1 (ends v g x).2 = g.L₀*(splice g E).q := by
    simp only [ends,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg h]
    simp only [frame]; split <;> simp [unit]
  simp only [sum_filter,Fintype.sum_prod_type,len]
  simp only [splice] at h ⊢
  simp [Rail.length,Rail.excess,Contact.joins,Real.sqrt_sq h,-mul_inv_rev,sum_add_distrib]


def sign (f : Point E → I → ℤ) (p : Point E × I) (x : Point E) :=
  if x = p.1 then f p.1 p.2 else 0

omit [Fintype I] in
theorem joined (f : Point E → I → ℤ) (p : Point E × I) (x : Point E) :
    (∏ e : Fin E × Fin 2, wire (Fin 2) ℝ (x e.1 e.2,p.1 e.1 e.2)) * (f p.1 p.2:ℝ) =
      (sign f p x:ℝ) := by
  by_cases h : x = p.1
  · simp [h,wire,sign]
  have ne : ∃ j t, x j t ≠ p.1 j t := by
    by_contra! e
    exact h (funext fun j => funext (e j))
  obtain ⟨j,t,ne⟩ := ne
  rw [prod_eq_zero (mem_univ (j,t)) (by simp [wire,ne])]
  simp [sign,h]

theorem evaluate (f : Point E → I → ℤ) (x : Point E) :
    ∑ p, (sign f p x:ℝ) = ∑ i, (f x i:ℝ) := by
  rw [Fintype.sum_prod_type]
  simp [sign]

end AtgCheck.TagRoute.Call.Center
