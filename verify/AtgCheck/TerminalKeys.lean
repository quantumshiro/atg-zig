import AtgCheck.TaskContract

/-! A shared trie for every occurrence of a serialized tree, including
all local assignments. Headers are interned independently of the order
of the tasks and of the external powers multiplying each block. -/
noncomputable section
namespace AtgCheck.Terminal
open Finset Tasks
open scoped Classical

structure Catalog where
  headers : Finset (List Node)

namespace Catalog
variable (c : Catalog)

abbrev Row := Σ h : ↥c.headers, Fin (inputs h.val) → Bool

def encode (r : c.Row) : Key :=
  ⟨r.1.val, ⟨List.ofFn r.2,List.length_ofFn⟩⟩

def keys := (univ.image c.encode).toList

theorem distinct : c.keys.Nodup := nodup_toList _

theorem rows : c.keys.length ≤ ∑ h ∈ c.headers, 2 ^ inputs h := by
  rw [keys,length_toList]
  refine card_image_le.trans ?_
  rw [card_univ]
  unfold Row
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  exact (sum_attach c.headers (fun h => 2 ^ inputs h)).le

variable {V X M T : Type} (g : Ports V X M T)

theorem covers (used : ∀ v, g.nodes v ∈ c.headers) : g.Covers c.keys := by
  intro x b v
  rw [keys,mem_toList,mem_image]
  exact ⟨⟨⟨g.nodes v,used v⟩,fun i => Ports.deliver x b (g.wires ⟨v,i⟩)⟩,mem_univ _,rfl⟩

end Catalog

variable {I V X T : Type} [Fintype I] [Fintype V] {size : I → ℕ}
  (g : ∀ i, Ports V X (Fin (size i)) T)

def collect : Catalog := ⟨univ.image (fun u : I × V => (g u.1).nodes u.2)⟩

theorem used (i : I) (v : V) : (g i).nodes v ∈ (collect g).headers :=
  mem_image.mpr ⟨(i,v),mem_univ _,rfl⟩

end AtgCheck.Terminal
