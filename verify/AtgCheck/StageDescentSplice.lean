import AtgCheck.StageDescentPrices

noncomputable section
namespace AtgCheck.StageDescent
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Finset Filter
open scoped Classical Topology

/-! Geometric accounting for series connections on the original
rails. The external frame is dilated by L=L₀q. The constants
in Geometry are fixed across all layers. -/

structure Geometry where
  C : ℝ
  η : ℝ
  L₀ : ℝ
  pos : 0 < η
  nonneg : 0 ≤ C
  large : 3 ≤ L₀
  margin : 4*C ≤ η*L₀

namespace Geometry
variable (g : Geometry)

def delta := g.η / (2*g.L₀)
theorem pos_scale : 0 < g.L₀ := by linarith [g.large]
theorem positive : 0 < g.delta := div_pos g.pos (mul_pos (by norm_num) g.pos_scale)

lemma rebate {q : ℝ} (h : 0 < q) :
    2*(g.C*q/g.L₀) + g.L₀*q*g.delta ≤ g.η*q := by
  have pos := g.pos_scale
  unfold delta
  field_simp
  linarith only [g.margin]

end Geometry

/-- Old pins occupy the same axial location. Each new catalyst
occupies two units of length already paid by its cell. -/
structure Contact where
  position : ℝ
  catalyst : Bool

namespace Contact

def radius (c : Contact) : ℝ := if c.catalyst then 1 else 0
def left (c : Contact) := c.position - c.radius
def right (c : Contact) := c.position + c.radius

def joins (a b : ℝ) : List Contact → ℝ
  | [] => b-a
  | x::xs => |x.left-a| + joins x.right b xs

def ordered (a b : ℝ) : List Contact → Prop
  | [] => a ≤ b
  | x::xs => a ≤ x.left ∧ ordered x.right b xs

def count : List Contact → ℕ
  | [] => 0
  | x::xs => (if x.catalyst then 1 else 0) + count xs

theorem total (xs : List Contact) (a b : ℝ) (ok : ordered a b xs) :
    joins a b xs = b-a - 2*count xs := by
  induction xs generalizing a with
  | nil => simp [joins,count]
  | cons x xs ih =>
    rw [ordered] at ok
    rw [joins,abs_of_nonneg (sub_nonneg.mpr ok.1),ih _ ok.2,count,left,right,radius]
    split <;> push_cast <;> ring

end Contact

structure Rail (g : Geometry) (q : ℝ) where
  events : List Contact
  order : Contact.ordered (-(g.L₀*q)) (g.L₀*q) events
  start : ℝ
  stop : ℝ
  transverseSq : ℝ
  first : -(3*q/2) ≤ start
  last : stop ≤ 3*q/2
  offAxis : transverseSq ≤ g.C*q^2

namespace Rail
variable {g : Geometry} {q : ℝ}

def excess (axial verticalSq : ℝ) := Real.sqrt (axial^2+verticalSq) - axial

theorem end_bound (pos : 0 < q) {s z : ℝ} (large : g.L₀*q ≤ 2*s)
    (d : z ≤ g.C*q^2) : excess s z ≤ g.C*q/g.L₀ := by
  have l := g.pos_scale
  have c := g.nonneg
  have ns : 0 ≤ s := by nlinarith [mul_pos l pos]
  have nn : 0 ≤ g.C*q/g.L₀ := by positivity
  have area := mul_le_mul_of_nonneg_right large nn
  have eq : (g.L₀*q)*(g.C*q/g.L₀) = g.C*q^2 := by field_simp
  rw [eq] at area
  apply sub_le_iff_le_add.mpr
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by nlinarith [sq_nonneg (g.C*q/g.L₀)]⟩

def length (r : Rail g q) :=
  Contact.joins (-(g.L₀*q)) (g.L₀*q) r.events +
    excess (g.L₀*q+r.start) r.transverseSq + excess (g.L₀*q-r.stop) r.transverseSq

theorem bound (r : Rail g q) (pos : 0 < q) :
    r.length ≤ 2*(g.L₀*q) - 2*Contact.count r.events + 2*(g.C*q/g.L₀) := by
  have room := mul_le_mul_of_nonneg_right g.large pos.le
  have a := end_bound pos (s:=g.L₀*q+r.start) (by linarith [r.first]) r.offAxis
  have b := end_bound pos (s:=g.L₀*q-r.stop) (by linarith [r.last]) r.offAxis
  rw [length,Contact.total _ _ _ r.order]
  linarith

end Rail

structure Splice (g : Geometry) (E : ℕ) where
  q : ℝ
  pos : 0 < q
  rail : Fin E → Rail g q

namespace Splice
variable {g : Geometry} {E : ℕ} (s : Splice g E)

def pairs := ∑ i, Contact.count (s.rail i).events
def length := ∑ i, (s.rail i).length

theorem total : s.length ≤ 2*(g.L₀*s.q)*E - 2*s.pairs + 2*(g.C*s.q/g.L₀)*E := by
  apply (sum_le_sum (s:=univ) (fun i _ => (s.rail i).bound s.pos)).trans
  rw [sum_add_distrib,sum_sub_distrib]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pairs,Nat.cast_sum,Finset.mul_sum]
  exact le_of_eq (by ring)

/-- The saving grows linearly with U, whereas only the two end
segments have excess. The catalyst debit cancels exactly. -/
theorem price {M U : ℝ} (enough : g.η*s.q*E ≤ U/(2*M)) :
    2*s.pairs - U/(2*M) + s.length ≤ (g.L₀*s.q) * ((2-g.delta)*E) := by
  have r := mul_le_mul_of_nonneg_right (g.rebate s.pos) (Nat.cast_nonneg E)
  linarith only [s.total,r,enough]

theorem wired {F X I J : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [Finite X] [Fintype I] [Fintype J] {L : Layout F X} {x : X → ℝ}
    {M U : ℝ} (enough : g.η*s.q*E ≤ U/(2*M))
    (objects : I → Obj ℝ F) (center : I → F) (edges : J → F × F)
    (build : (Frame.cells objects center * Frame.wires edges).Res
      (Obj.map (fun a => (g.L₀*s.q) • a) (tensorObj L x)))
    (pay : ∀ p : I → Spatial ℝ F, (∀ i, objects i ≠ 0) →
      ∑ i, (p i).1 (objects i) ≤ 2*s.pairs - U/(2*M))
    (distance : ∑ j, dist (edges j).1 (edges j).2 ≤ s.length) :
    Frame.cost L x ((2-g.delta)*E) :=
  Frame.wired (mul_pos g.pos_scale s.pos) objects center edges build pay
    ((add_le_add le_rfl distance).trans (s.price enough))

end Splice
end AtgCheck.StageDescent
