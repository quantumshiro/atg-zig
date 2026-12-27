import AtgCheck.ZigTensorIndex
import Mathlib.Algebra.BigOperators.Fin

/-! Every local digit is one OpenAI site. The same layout is
transported to the physical linear index by the explicit radix
bijection. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {ds cs es : List ℕ}
namespace Coord
open OAI.NumberTheory.Transcendence.Tensor

noncomputable def sites (ds : List ℕ) : Layout (Fin ds.length) (Coord ds) :=
  Layout.pi (fun i => Layout.atom i (Fin (ds.get i)))

theorem site_eq (i : Fin ds.length) (x y : Coord ds) :
    (sites ds).rel i x y ↔ x i = y i := by
  constructor
  · exact fun h => h i rfl
  intro h j he
  exact he ▸ h

noncomputable def physical (ds : List ℕ) : Layout (Fin ds.length) (Fin ds.prod) :=
  (sites ds).comap (order ds).symm

theorem local_index :
    (sites ds).Local (physical ds) (order ds) := by
  intro i x y h
  simpa only [physical,Layout.rel_comap,Equiv.symm_apply_apply] using h

theorem local_coordinate :
    (physical ds).Local (sites ds) (order ds).symm := fun _ _ _ h => h

theorem physical_eq (i : Fin ds.length) (j k : Fin ds.prod) :
    (physical ds).rel i j k ↔ coordinate j i = coordinate k i :=
  site_eq i _ _

theorem card (ds : List ℕ) : Fintype.card (Coord ds) = ds.prod :=
  (Fintype.card_congr (order ds)).trans (Fintype.card_fin _)

theorem list_supp (x : Coord ds) (i : Fin ds.length) (y : Coord ds) :
    (sites ds).rel i x y ↔ (digits x)[i.val]'(i.isLt.trans_eq (length x).symm) =
      (digits y)[i.val]'(i.isLt.trans_eq (length y).symm) := by
  rw [site_eq,get,get,Fin.val_inj]

theorem slots {ds : List ℕ} (hd : 0 < ds.prod) : Nonempty (Coord ds) :=
  ⟨coordinate ⟨0,hd⟩⟩

theorem sum [AddCommMonoid A] (f : ℕ → A) (ds : List ℕ) :
    (∑ i ∈ Finset.range ds.prod, f i) = ∑ x : Coord ds, f (index x).val := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Fintype.sum_equiv (order ds) _ _ (fun _ => rfl)).symm

end Coord
end AtgCheck.Zig.Dense
