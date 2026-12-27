import AtgCheck.TerminalKeys
import AtgCheck.IslandRam

/-! Grouping a list of alternatives by their powers of two. A bucket
contains the original indices, so equal tables at distinct indices
contribute separately. Each bucket uses one signed RAM menu. -/
noncomputable section
namespace AtgCheck.Terminal
open Tasks.Panel Finset
open scoped Classical

def height (b : Block) (t : b.T) : ℕ :=
  Nat.clog 2 ((univ.filter (fun v => b.ports.owner v=t)).sup (Packets.recordSize b))

theorem fits (b : Block) : Packets.Fits b (height b) := by
  intro v
  refine le_trans ?_ (Nat.le_pow_clog (by decide : 1 < 2) _)
  exact le_sup (mem_filter.mpr ⟨mem_univ v,rfl⟩)

variable {I : Type} [Fintype I] (e : I → ℤ) (b : I → Block)

abbrev Power := ↥(univ.image e)
abbrev Loc (z : Power e) := {i : I // e i = z.val}

def menu (z : Power e) : Islands.Menu where
  Local := Loc e z
  plans i := b i.val
  low i := height (b i.val)
  fits i := fits (b i.val)

def desc (z : Power e) : Islands.Descriptor 1 1 where
  cap _ := 0
  block _ := menu e b z
  exponent := z.val
  negative := false

theorem coefficient (z : Power e) : (desc e b z).value =
    ∑ i : Loc e z, (2:ℚ)^(e i.val) * ((b i.val).signed:ℚ) := by
  have h : (desc e b z).value = (2:ℚ)^z.val * ((menu e b z).signed:ℚ) := by
    simp [Islands.Descriptor.value,Islands.Descriptor.sign,Islands.Descriptor.cell,desc]
  rw [h,Islands.Menu.value,Int.cast_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [i.property]
  rfl

theorem paths (z : Power e) : (desc e b z).count = ∑ i : Loc e z, (b i.val).paths := by
  have h : (desc e b z).count = (menu e b z).count := by
    simp [Islands.Descriptor.count,desc]
  exact h.trans (menu e b z).paths

def flatten : (Σ z : Power e, Loc e z) ≃ I where
  toFun w := w.2.val
  invFun i := ⟨⟨e i,mem_image_of_mem _ (mem_univ _)⟩,i,rfl⟩
  left_inv := by
    rintro ⟨⟨z,h⟩,i,q⟩
    change e i = z at q
    subst z
    rfl
  right_inv _ := rfl

theorem regroup {A : Type} [AddCommMonoid A] (f : I → A) :
    (∑ z : Power e, ∑ i : Loc e z, f i.val) = ∑ i, f i := by
  rw [← (flatten e).sum_comp f,Fintype.sum_sigma]
  rfl

theorem realize :
    (IslandRam.Cells.direct (desc e b)).signed =
      ∑ i, (2:ℚ)^(e i) * ((b i).signed:ℚ) ∧
    ((IslandRam.Cells.direct (desc e b)).support.card:ℤ) = ∑ i, (b i).paths := by
  obtain ⟨u,v⟩ := IslandRam.complete (desc e b)
  rw [← Islands.exact_sum, Islands.stage] at u
  rw [← Islands.exact_paths, Islands.population] at v
  refine ⟨u.trans ?_,v.trans ?_⟩
  · exact (sum_congr rfl (fun z _ => coefficient e b z)).trans
      (regroup e (fun i => (2:ℚ)^(e i) * ((b i).signed:ℚ)))
  exact (sum_congr rfl (fun z _ => paths e b z)).trans (regroup e (fun i => (b i).paths))

end AtgCheck.Terminal
