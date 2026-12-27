import AtgCheck.TagRouteOffsets

/-! Reverse delayed call. Old slots occupy the output prefix. Strictly increasing tags on the dummy suffix force all complementary addresses and every new bit. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Radix
open Packing
variable {L q d b m g a r : ℕ}

namespace Reverse
variable {W : Type} [Zero W] (h : q ≤ m)

def old : Fin q ↪ Fin m := ⟨Fin.castLE h,Fin.castLE_injective h⟩

lemma suffix : Complete.idle (old h) = {i : Fin m | q ≤ i.val} := by
  ext i
  change (¬ ∃ j, old h j = i) ↔ q ≤ i.val
  constructor
  · exact fun a => le_of_not_gt fun e => a ⟨⟨i.val,e⟩,rfl⟩
  rintro a ⟨j,rfl⟩
  exact j.isLt.not_ge a

def accept (target : Fin q ↪ Fin m) (x : Fin q → W)
    (u : (Fin m → Fin m) × (Fin m → W)) :=
  Tag.Valid u.1 u.2 (Complete.fill (old h) x) ∧
  (∀ i, u.1 (old h i) = target i) ∧ StrictMonoOn u.1 {i | q ≤ i.val}

theorem check (target : Fin q ↪ Fin m) (x : Fin q → W)
    (u : (Fin m → Fin m) × (Fin m → W)) :
    accept h target x u ↔ u = (⇑(Complete.address target (old h)),Complete.fill target x) := by
  constructor
  · rintro ⟨a,e,t⟩
    have v : Complete.Valid target (old h) u.1 := ⟨a.1,e,by rwa [suffix]⟩
    have eq := (Complete.canonical_iff _ _ _).mp v
    refine Prod.ext eq (funext fun i => ?_)
    obtain ⟨j,rfl⟩ := a.1.2 i
    rw [← a.2 j,eq]
    exact (Complete.transports target (old h) x).2 j
  rintro rfl
  exact ⟨Complete.transports target (old h) x,Complete.active target (old h),
    by rw [← suffix h]; exact (Complete.valid ..).2.2⟩

theorem unique (target : Fin q ↪ Fin m) (x : Fin q → W) :
    ∃! u, accept h target x u := by
  simp only [check]
  exact ⟨_,rfl,fun _ e => e⟩

end Reverse
end Radix

end AtgCheck.TagRoute
