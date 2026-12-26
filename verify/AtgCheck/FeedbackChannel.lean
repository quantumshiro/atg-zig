import AtgCheck.FeedbackCapacity

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

/-! A partial assignment of the shared word. Beyond mandatory rail
copies and padding, each trace fixes its own tile and output traffic.
The remaining bits are the free internal messages of the main tasks. -/

structure Channel (X : Type) (l : ℕ) where
  pack : Pack X l
  Free : Type
  Checked : Type
  [free : Fintype Free]
  [checked : Fintype Checked]
  fields : pack.Bit ≃ Free ⊕ Checked

attribute [instance] Channel.free Channel.checked

namespace Channel
variable {X : Type} {l : ℕ} (c : Channel X l)

def split : (c.pack.Bit → Bool) ≃ (c.Free → Bool) × (c.Checked → Bool) :=
  (c.fields.arrowCongr (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow ..)

def data (z : Word l) := (c.split (c.pack.fromWord z)).1
def reports (z : Word l) := (c.split (c.pack.fromWord z)).2

def fixed (x : X) (v : c.Checked → Bool) (z : Word l) :=
  c.pack.legal x z ∧ c.reports z = v

def write (x : X) (v : c.Checked → Bool) (r : c.Free → Bool) :=
  c.pack.toWord x (c.split.symm (r,v))

theorem reads (x : X) (v : c.Checked → Bool) (r : c.Free → Bool) :
    c.fixed x v (c.write x v r) ∧ c.data (c.write x v r) = r := by
  refine ⟨⟨c.pack.checked ..,?_⟩,?_⟩ <;>
    simp only [reports,data,write,c.pack.unpad,c.split.apply_symm_apply]

def legal (x : X) (v : c.Checked → Bool) : (c.Free → Bool) ≃ {z // c.fixed x v z} where
  toFun r := ⟨c.write x v r,(c.reads x v r).1⟩
  invFun z := c.data z.val
  left_inv r := (c.reads x v r).2
  right_inv z := by
    apply Subtype.ext
    obtain ⟨z,hz⟩ := z
    change c.write x v (c.data z) = z
    rw [write,←hz.2,data,reports,Prod.mk.eta,c.split.symm_apply_apply,
      c.pack.canonical hz.1]

theorem select (x : X) (v : c.Checked → Bool) (f : (c.Free → Bool) → ℝ) :
    (∑ z, if c.fixed x v z then f (c.data z) else 0) = ∑ r, f r := by
  rw [←sum_filter,sum_subtype _ (show ∀ z, z ∈ univ.filter (c.fixed x v)
    ↔ c.fixed x v z by simp)]
  exact Fintype.sum_equiv (c.legal x v).symm _ _ (fun _ => rfl)

end Channel
end AtgCheck.Feedback
