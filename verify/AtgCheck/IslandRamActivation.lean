import AtgCheck.IslandRamImage

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! Load-time checks for an arbitrary family. The empty family and
zero-position blocks need no special assumptions. -/
namespace Region
variable {I : Type} [Fintype I] {g : I → Graph} {k b : ℕ}
  (hb : 0 < b) {p : Ports g k} {x : Fin k → Bool}

lemma allocated_le (g : I → Graph) (k b : ℕ) : size g k b ≤ capacity g k b :=
  Nat.le_add_right ..

lemma choices_le (g : I → Graph) (k b : ℕ) :
    Fintype.card I ≤ capacity g k b :=
  (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)

theorem ready (small : capacity g k b ≤ 2^b) (h : Agrees p x) (i : I) :
    (build hb p i).Ready (size g k b) (memory hb p x) := by
  constructor
  · exact lower _ _ _ _
  · intro j
    have t := pins hb p x (p i j)
    exact ⟨t.1,t.2.trans (h _ _)⟩
  · exact ⟨(locate g k b _).isLt,one_eq ..⟩
  · intro j _
    exact ⟨(locate g k b _).isLt,mask_eq hb p x i j⟩
  · intro a
    have c := allocated g k b ⟨i,a⟩
    exact ⟨c.trans ((allocated_le ..).trans small),c,table_eq hb p x ⟨i,a⟩⟩
  · intro a
    exact ⟨(locate g k b _).isLt,plus_eq hb p x ⟨i,a⟩⟩

/-- A width-independent memory bound. -/
def reserve (g : I → Graph) (k : ℕ) :=
  k + (1 + (Fintype.card (Mark g) + Fintype.card (Point g)*columns g))
    + stride g * Fintype.card I

theorem fits (g : I → Graph) (k b : ℕ) (h : reserve g k ≤ 2^b) :
    capacity g k b ≤ 2^b := by
  apply le_trans _ h
  exact Nat.add_le_add_right (Nat.add_le_add_right (Contiguous.small b k) _) _

theorem eventually (g : I → Graph) (k : ℕ) :
    ∀ᶠ b : ℕ in Filter.atTop, capacity g k b ≤ 2^b := by
  filter_upwards [Filter.eventually_ge_atTop (reserve g k)] with b t
  exact fits g k b (t.trans (Nat.lt_two_pow_self).le)

end Region

end AtgCheck.IslandRam
