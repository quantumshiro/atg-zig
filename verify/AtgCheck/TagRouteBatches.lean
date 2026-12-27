import AtgCheck.TagRouteGroup

/-! Batch counts are exact and each group fits one common pair of compactors. Every actual transport appears exactly once, whether its index belongs to a full or an incomplete batch. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Packing
variable {w h b m u v : ℕ}

namespace Group
variable (G : Group n h)

def count (f : Fin m → Bool) := ∑ i, if f i then 1 else 0

lemma room : G.actual ≤ n := by
  simpa using Fintype.card_le_of_injective _ G.src.injective

lemma flags : count G.flag = slots G.actual h := by
  have e := ordered G.room G.positive
  have t : (∑ _ : Fin (slots G.actual h), (1:ℕ)) = slots G.actual h := by simp
  refine Eq.trans ?_ t
  symm
  refine Fintype.sum_of_injective (Fin.castLE e) (Fin.castLE_injective e) _ _ ?_ ?_
  · intro i hi
    exact if_neg fun a => hi ⟨⟨i.val,of_decide_eq_true a⟩,rfl⟩
  exact fun i => (if_pos (decide_eq_true i.isLt)).symm

open Compact

theorem routes {c : ℕ} (A : Banks n (2*h) c (2*h/16)) (hn : 0 < n)
    (hc : 0 < c) (t : Child n h) :
    ∃ a b : G.Job t ↪ Fin (2*h),
      (∀ i, Adjacent A (G.src i.val) (a i)) ∧
      (∀ i, Adjacent A (G.dst i.val) (b i)) ∧
      ∀ (W : Type) [Zero W] (x : G.Job t → W), ∃! r : (Fin (2*h) → Fin (2*h)) × (G.Job t → W),
        Complete.Valid a b r.1 ∧ Tag.Switch (G.flag t) r.1
          (Complete.fill a x) (Complete.fill b r.2) := by
  let e : G.Job t ↪ Fin G.actual := ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨a,b,u,v,x⟩ := Compactor.both A hn hc (e.trans G.src) (e.trans G.dst)
    (by simpa using G.full t)
  exact ⟨a,b,u,v,fun W _ => x W (G.flag t) (G.enabled t)⟩

lemma covers (i : Fin G.actual) :
    ∃! t : Child n h, i.val/h = t.val := by
  have b := (eligible G.positive i).trans_le (ordered G.room G.positive)
  exact ⟨⟨_,b⟩,rfl,fun _ e => Fin.ext e.symm⟩

end Group
end Packing

end AtgCheck.TagRoute
