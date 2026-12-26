import AtgCheck.Acceleration
import OAI.NumberTheory.HeckeWeil.Flats.Barrier.Sound

/-! A joint version of the OpenAI acceleration conclusions. The
function d is chosen once for all worker inputs. Its denominator
budget is the exponent budget of the common SIMD machine. -/
noncomputable section
namespace AtgCheck.Acceleration
open OAI.NumberTheory.HeckeWeil.Flats Speed Speed.Assemble
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open scoped Classical
local instance : Laws := Laws.hwAssembled
variable {c : Scale}

open OAI.NumberTheory.HeckeWeil.T (ExactPrice)
open Filter

def Certified (c : Scale) : Prop :=
  ∀ (π : c.Partition) (w : c.Worker), c.Taggable w →
    ∃ (f : c.Fast) (d : Tape c → ℚ),
      (∀ x, Near (c.r^5*c.E) (∏ t, w (x t)) (f.eval x + d x)) ∧
      (∀ x, Ent (-(c.fastExp:ℤ)) (d x)) ∧
      Saving π (c.E * c.s ^ ⌜400⌝) c.speedSave d

theorem certificate (limit : radixFee (radixD c.M) ≤ c.r0) (has : Boxed c) :
    Certified c := by
  obtain ⟨layout,boxes⟩ := has
  intro π w tag
  have all (s : Stage c) (e : s.layout = layout) : Nonempty (Speed.Box s.layout s.focus) :=
    e.symm ▸ boxes s.focus
  obtain ⟨_,r,d,t,h,near⟩ := partial_sum limit layout all π w tag _ le_rfl
  refine ⟨End.fast r (last t),fun x => ∑ j, d j x,?_,?_,?_⟩
  · intro x
    rw [End.exact_eval]
    exact (near x).mono (by omega)
  · exact fun x => Ent.sum (fun j => (h j).height x)
  exact Saving.sum (fun j => (h j).saving) (by oom) (by oom)

theorem Certified.speed (h : Certified c) : c.Speed := by
  intro π w tag
  obtain ⟨f,d,near,_,saved⟩ := h π w tag
  exact ⟨f,d,near,saved.bound,saved.price⟩

/-- A single simultaneous witness for all assignments. The high
correction is an integral multiple, the low one an absolute residual.
Prices use the OpenAI exact-price interface at every compatible layout. -/
theorem Certified.split (h : Certified c)
    (π : c.Partition) (w : c.Worker) (tag : c.Taggable w) :
    ∃ (f : c.Fast) (C : Tape c → ℚ) (G : Tape c → ℤ) (L : Tape c → ℚ),
      (∀ x, (∏ t, w (x t)) - f.eval x =
        C x + 2^(1000*c.E) * (G x : ℚ) + L x) ∧
      (∀ x, |L x| ≤ 2^(-((1000*c.E:ℕ):ℤ))) ∧
      (∀ x, Ent (-(c.fastExp:ℤ)) (C x)) ∧
      (∀ x, |C x| ≤ 2^(c.E * c.s ^ ⌜400⌝)) ∧
      ∀ s : c.Tick → c.Setting, ∀ H : ExactPrice (Point c.k) ℚ,
        ∀ layout : OAI.NumberTheory.Transcendence.Tensor.Layout (Point c.k) (c.Tick → c.Socket),
        layout.view = c.socketView π →
        H.val layout (fun x => C (populate s x)) ≤
          Barrier.bit ((c.fullPrice:ℝ) - c.speedSave) := by
  obtain ⟨f,d,near,height,saved⟩ := h π w tag
  have plenty : 1000*c.E ≤ c.r^5*c.E := by oom
  choose g hg using fun x => (near x).mono plenty
  refine ⟨f,d,g,_,?_,hg,height,saved.bound,?_⟩
  · intro x
    ring
  intro s H l eq
  apply Barrier.bound
  rw [eq]
  exact saved.price s

variable {k g : ℕ}

theorem large (k : ℕ) : Scale.Large k (fun c => radixFee (radixD c.M) ≤ c.r0) := by
  exact Eventually.of_forall fun M =>
    (eventually_ge_atTop (radixFee (radixD M))).mono fun R0 h =>
      Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
        fun c _ a b _ _ => by
          change radixFee (radixD c.M) ≤ c.r0
          rw [a,c.r0_eq,b]
          exact h.trans Nat.lt_two_pow_self.le

theorem accelerate (k2 : 2 ≤ k) (gap : Mesh.Gap (k+1) g) :
    Scale.Large k Certified := by
  let kit := Speed.Box.boxAPI
  have boxes := kit.boxes k k2 (Mesh.missing_iff.mpr ⟨g,gap⟩)
  exact ((large k).and boxes).mono fun _ _ h => certificate h.1 h.2

/-- Feed the very same machine to the diagonal controller. No use of
the all-dimensional flat existence theorem or the closing barrier. -/
theorem self_application (k2 : 2 ≤ k) (gap : Mesh.Gap (k+1) g) :
    Scale.Large k fun c => c.Feedback ∧ Certified c ∧ c.Trip := by
  refine ((Cycle.feedback (by omega) gap).and (accelerate k2 gap)).mono ?_
  intro c _ h
  exact ⟨h.1,h.2,Diag.diagonal c h.1 h.2.speed⟩

end AtgCheck.Acceleration
