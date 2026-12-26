import AtgCheck.AppRegisters
import OAI.NumberTheory.Transcendence.TensorRate.Recession
import OAI.NumberTheory.Transcendence.TensorRate.Crossing

/-! Segment extrusion, upper bound via convexity and an exact
two-site recession term. Works for any finite family of words. -/
noncomputable section
namespace AtgCheck.Abelian
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical
open Finset
variable {K E C D J X Y : Type} [Field K]

open Filter Topology

namespace Ket
variable (P : Ket E C)

def fork : Ket (E ⊕ E) C where
  X := P.X × P.X
  lay := (P.push Sum.inl).lay.prod (P.push Sum.inr).lay
  word c := (P.word c, P.word c)
  inj := fun _ _ h => P.inj (congrArg Prod.fst h)

lemma sees_inl (s : E) (c d : C) :
    P.fork.sees (.inl s) c d ↔ P.sees s c d := by
  change ((∀ t, Sum.inl t = (Sum.inl s : E ⊕ E) → P.sees t c d) ∧
    (∀ t, Sum.inr t = (Sum.inl s : E ⊕ E) → P.sees t c d)) ↔ _
  simp

lemma sees_inr (s : E) (c d : C) :
    P.fork.sees (.inr s) c d ↔ P.sees s c d := by
  change ((∀ t, Sum.inl t = (Sum.inr s : E ⊕ E) → P.sees t c d) ∧
    (∀ t, Sum.inr t = (Sum.inr s : E ⊕ E) → P.sees t c d)) ↔ _
  simp

lemma sees_push {T : Type} (a : E → T) (s : T) (c d : C) :
    (P.push a).sees s c d ↔ ∀ t, a t = s → P.sees t c d := Iff.rfl

lemma fork_push (a b : E → E) (s : E) (c d : C) :
    (P.fork.push (Sum.elim a b)).sees s c d ↔
      (∀ t, a t = s → P.sees t c d) ∧ (∀ t, b t = s → P.sees t c d) := by
  rw [sees_push]
  constructor
  · exact fun h => ⟨fun t e => (P.sees_inl ..).mp (h (.inl t) e),
      fun t e => (P.sees_inr ..).mp (h (.inr t) e)⟩
  rintro ⟨l,r⟩ (i|i) e
  · exact (P.sees_inl ..).mpr (l i e)
  exact (P.sees_inr ..).mpr (r i e)

lemma all_sites (c d : C) : (∀ t, P.sees t c d) ↔ c = d :=
  ⟨fun h => P.inj (P.lay.separate h),by rintro rfl _; exact P.lay.refl ..⟩

variable [Finite C] [Nonempty C] (p : Price K E)

lemma colocated :
    p (Obj.map (Sum.elim id id) (P.fork.obj K)) = p (P.obj K) := by
  refine (P.fork.push (Sum.elim id id)).price_eq p P ?_
  intro s c d
  simp [fork_push]

lemma endwords (u v : E) :
    p (Obj.map (Sum.elim (fun _ => u) (fun _ => v)) (P.fork.obj K)) =
      p.d u v * bits C := by
  let b : Bool → E := fun i => if i then v else u
  rw [← p.edge, Raw.edge_label,← label_obj]
  refine (P.fork.push _).price_eq p (label C b) ?_
  intro s c d
  rw [fork_push,sees_label]
  simp only [Bool.forall_bool,b,Bool.false_eq_true,if_false,if_true]
  constructor
  · rintro ⟨x,y⟩
    exact ⟨fun e => (P.all_sites _ _).mp (fun t => x t e.symm),
      fun e => (P.all_sites _ _).mp (fun t => y t e.symm)⟩
  exact fun h => ⟨fun i e => (P.all_sites _ _).mpr (h.1 e.symm) i,
    fun i e => (P.all_sites _ _).mpr (h.2 e.symm) i⟩

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def segment (v : E) := P.fork.push (Sum.elim id (· + v))

omit [InnerProductSpace ℝ E] [Finite C] [Nonempty C] in
lemma sees_segment (v s : E) (c d : C) :
    (P.segment v).sees s c d ↔ P.sees s c d ∧ (∀ t, t + v = s → P.sees t c d) := by
  rw [segment,fork_push]
  simp

theorem upper (hp : p.d = dist) (v : E) :
    p ((P.segment v).obj K) ≤ p (P.obj K) + ‖v‖ * bits C := by
  let := PriceHull.holds
  let f : E ⊕ E → E := Sum.elim id id
  let g : E ⊕ E → E := Sum.elim (fun _ => 0) (fun _ => v)
  have comb : Sum.elim (id : E → E) (· + v) = fun i => f i + g i := by
    funext i
    cases i <;> simp [f,g]
  rw [segment,push_obj,comb]
  apply le_of_tendsto (Crossing.tendsto_place p (P.fork.obj K) (l := 𝓝[>] (0:ℝ))
    (fun t i => (1-t) • f i + g i) _ (fun i => ?_))
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with t ht
    have h := Expand.convex hp (P.fork.obj K) f
      (fun i => t⁻¹ • g i) (t := t) ⟨ht.1.le,ht.2.le⟩
    simp_rw [smul_inv_smul₀ ht.1.ne'] at h
    apply le_trans h
    refine add_le_add ?_ ?_
    · rw [show f = Sum.elim id id from rfl,P.colocated p]
      exact mul_le_of_le_one_left (p.nonneg _) (sub_le_self _ ht.1.le)
    have e : (fun i => t⁻¹ • g i) =
        Sum.elim (fun _ => (0:E)) (fun _ => t⁻¹ • v) := by
      funext i
      cases i <;> simp [g]
    rw [e,P.endwords p,hp,dist_zero_left,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ht.1).le,
      ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ ht.1.ne',one_mul]
  rw [hp,← tendsto_iff_dist_tendsto_zero]
  have c : Continuous (fun t : ℝ => (1-t) • f i + g i) := by fun_prop
  simpa using (c.tendsto 0).mono_left nhdsWithin_le_nhds

end Ket
end AtgCheck.Abelian
