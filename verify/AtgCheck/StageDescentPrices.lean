import AtgCheck.StageDescentLayer

noncomputable section
namespace AtgCheck.StageDescent
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Finset Filter
open scoped Classical Topology

/-! Charges for one fixed exterior placement. Pulling a spatial
price back by the inverse dilation and multiplying by the scale
tests a far-frame contraction against another genuine spatial price. -/

namespace Frame
variable {F X : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable [Finite X] {L : Layout F X} {x : X → ℝ} {u : ℝ}

def cost (L : Layout F X) : StageDescent.Price X :=
  fun v c => ∀ p : Spatial ℝ F, Fits p.1 (tensorObj L v) c

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem laws {s : Finset F} (on : L.supp ⊆ s) : Laws (cost L) (W s) where
  nonneg := W_nonneg _
  zero _ _ nz := (nz (tensorObj_zero.mpr rfl)).elim
  mono {_ _ _} h e p := (h p).mono e
  scale {v c} a h p := by
    apply (h p).res
    apply Obj.res_obj.mpr
    have g := Layout.res_mul v (L.pure_const a)
    rw [show (fun i => v i*a) = a • v from funext fun _ => mul_comm _ _] at g
    exact g
  sum {J} _ _ {v} {c} h p := by
    let := High.patch
    have pay := Fits.sum (fun j => h j p) on
    rw [p.wid_eq] at pay
    simpa only [bits,Nat.card_eq_fintype_card] using pay

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
def atScale (p : Spatial ℝ F) (d : ℝ) (h : 0 < d) : Spatial ℝ F :=
  ⟨(p.1.pull (fun a => d⁻¹ • a)).scale d h.le,by
    ext a b
    rw [TensorPrice.Price.d_scale, TensorPrice.Price.d_pull,p.2,dist_smul₀,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),mul_inv_cancel_left₀ h.ne']⟩

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
lemma far {d : ℝ} (h : 0 < d)
    (pay : ∀ p : Spatial ℝ F, Fits p.1 (Obj.map (fun a => d • a) (tensorObj L x)) (d*u)) :
    cost L x u := by
  intro p
  have g := fits_pull.mp (Fits.unscale h (pay (atScale p d h)))
  rw [Obj.map_map,show (fun a => d⁻¹ • a) ∘ (fun a : F => d • a) = id from
    funext fun _ => inv_smul_smul₀ h.ne' _,Obj.map_id] at g
  exact g

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
def atCell (p : Spatial ℝ F) (o : F) : Spatial ℝ F :=
  ⟨p.1.pull (o + ·),by
    ext a b
    rw [TensorPrice.Price.d_pull,p.2,dist_add_left]⟩

variable {I J : Type} [Fintype I] [Fintype J]

def wires (edges : J → F × F) :=
  ∏ j, (Raw.edge ℝ (edges j).1 (edges j).2 (Fin 2)).obj

def cells (objects : I → Obj ℝ F) (center : I → F) :=
  ∏ i, Obj.map (center i + ·) (objects i)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- Charge the discarded cells and every connecting wire once. The
restriction is the combinatorial part of the splicing construction. -/
theorem wired {d u b : ℝ} (hd : 0 < d)
    (objects : I → Obj ℝ F) (center : I → F) (edges : J → F × F)
    (build : (cells objects center * wires edges).Res
      (Obj.map (fun a => d • a) (tensorObj L x)))
    (local_pay : ∀ q : I → Spatial ℝ F, (∀ i, objects i ≠ 0) →
      ∑ i, (q i).1 (objects i) ≤ b)
    (total : b + ∑ j, dist (edges j).1 (edges j).2 ≤ d*u) :
    cost L x u := by
  apply far hd
  intro p
  have groups : Fits p.1 (cells objects center) b := by
    intro ne
    have nz (i : I) : objects i ≠ 0 := by
      intro e
      exact (prod_ne_zero_iff.mp ne i (mem_univ _)) (by simp [e])
    exact (p.1.prod_le _ _).trans (local_pay (fun i => atCell p (center i)) nz)
  have cable : Fits p.1 (wires edges) (∑ j, dist (edges j).1 (edges j).2) := by
    apply Fits.prod
    intro j _
    change p.1.d _ _ ≤ _
    rw [p.2]
  exact ((groups.mul cable).res build).mono total

end Frame
end AtgCheck.StageDescent
