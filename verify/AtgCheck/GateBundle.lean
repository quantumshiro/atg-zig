import AtgCheck.Chunks

/-! Every block returns its own diagonal. Coincident endpoints result
in one port, keeping all location maps injective. -/
noncomputable section
namespace AtgCheck.Motion
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open scoped Classical Pointwise RealInnerProductSpace

namespace Chunks
variable {I P E : Type} {D : I → Type}
    (c : Chunks D P) (g : Gate P) (a b : I → E)

abbrev tags : Bundle E where
  J := c.B
  P j := ↥({a (c.owner j),b (c.owner j)} : Finset E)
  A _ := g.Reg
  loc _ := Subtype.val
  neP _ := (Finset.insert_nonempty _ _).to_subtype

def left (j : c.B) : (tags c g a b).P j :=
  ⟨a (c.owner j),Finset.mem_insert_self ..⟩

def right (j : c.B) : (tags c g a b).P j :=
  ⟨b (c.owner j),Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

lemma either (j : c.B) (r : (tags c g a b).P j) :
    r = left c g a b j ∨ r = right c g a b j := by
  obtain ⟨s,hs⟩ := r
  rcases Finset.mem_insert.mp hs with e|e
  · exact .inl (Subtype.ext e)
  exact .inr (Subtype.ext (Finset.mem_singleton.mp e))

lemma tag_agree (y : (tags c g a b).Index) : (tags c g a b).Agree y ↔
    ∀ j, y j (left c g a b j) = y j (right c g a b j) := by
  refine ⟨fun h j => h j _ _, fun h j u v => ?_⟩
  rcases either c g a b j u with rfl|rfl <;>
    rcases either c g a b j v with rfl|rfl <;> first | rfl | exact h j | exact (h j).symm

lemma tag_ends (j : c.B) :
    (tags c g a b).ends j = {a (c.owner j), b (c.owner j)} := by
  change Finset.univ.image (Subtype.val : ↥({a (c.owner j),b (c.owner j)} : Finset E) → E) = _
  generalize ({a (c.owner j),b (c.owner j)} : Finset E) = u
  simp

lemma tag_load : (tags c g a b).load = Fintype.card c.B * bits g.Reg := by
  change (∑ _ : c.B, bits g.Reg) = _
  simp

lemma tag_return {s : Finset E} (inset : ∀ i, a i ∈ s ∧ b i ∈ s)
    {r : ℝ} (le : Fintype.card c.B * bits g.Reg ≤ r) : Returned s r (tags c g a b) := by
  refine ⟨?_,fun _ => Subtype.val_injective,by rwa [tag_load]⟩
  intro j u
  rcases either c g a b j u with rfl|rfl
  · exact (inset _).1
  exact (inset _).2

lemma tag_price [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    (tags c g a b).charge W = ∑ j, dist (a (c.owner j)) (b (c.owner j)) * bits g.Reg := by
  exact Finset.sum_congr rfl fun j _ => by rw [tag_ends,W_pair]

abbrev X (D : I → Type) := ∀ i, D i

def kernel (k : c.B → g.Alt) (y : X D × (tags c g a b).Index) (x : X D) : ℤ :=
  ∏ j, g.row (k j) (c.code j (y.1 (c.owner j))) (c.code j (x (c.owner j)))
    (y.2 j (left c g a b j)) (y.2 j (right c g a b j))

lemma unity (y : X D × (tags c g a b).Index) (x : X D) :
    ∑ k, kernel c g a b k y x = if x = y.1 then (tags c g a b).Y ℤ y.2 else 0 := by
  have same : (∀ j, c.code j (y.1 (c.owner j)) = c.code j (x (c.owner j))) ↔ x = y.1 :=
    ⟨fun h => (c.separates _ _ h).symm,by rintro rfl; simp⟩
  rw [Bundle.Y_apply,tag_agree]
  unfold kernel
  rw [← Fintype.prod_sum (fun j k => g.row k (c.code j (y.1 (c.owner j)))
    (c.code j (x (c.owner j))) (y.2 j (left c g a b j)) (y.2 j (right c g a b j)))]
  simp only [g.unity]
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ,forall_const,forall_and,same,ite_and]
  split_ifs <;> rfl

end Chunks
end AtgCheck.Motion
