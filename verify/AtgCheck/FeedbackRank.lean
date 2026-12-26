import AtgCheck.FeedbackConcentrator

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

namespace Router
open Equiv

/-! Rank selected intervals by source bundle and then by position.
An individual bundle contributes a consecutive run of at most U ranks,
so their residues modulo U are pairwise distinct. -/

structure Selection (N U R : ℕ) where
  row : Fin N → Finset (Fin U)
  total : ∑ i, (row i).card = R*U

namespace Selection
variable {N U R : ℕ} (s : Selection N U R)

abbrev Item := Σ i, s.row i

def offset (i : Fin N) := ∑ k ∈ Iio i, (s.row k).card

lemma before (i : Fin N) :
    s.offset i + (s.row i).card = ∑ j ∈ insert i (Iio i), (s.row j).card := by
  rw [sum_insert (by simp),add_comm]
  rfl

lemma next {i j : Fin N} (h : i < j) : s.offset i + (s.row i).card ≤ s.offset j := by
  rw [s.before]
  apply sum_le_sum_of_subset
  intro k hk
  rcases mem_insert.mp hk with rfl|e
  · exact mem_Iio.mpr h
  exact mem_Iio.mpr ((mem_Iio.mp e).trans h)

lemma room (i : Fin N) : s.offset i + (s.row i).card ≤ R*U := by
  rw [s.before,←s.total]
  exact sum_le_sum_of_subset (subset_univ _)

def place (i : Fin N) : s.row i ≃o Fin (s.row i).card := ((s.row i).orderIsoOfFin rfl).symm

def rank (x : s.Item) : Fin (R*U) :=
  ⟨s.offset x.1 + (s.place x.1 x.2).val,
    lt_of_lt_of_le (Nat.add_lt_add_left (s.place x.1 x.2).isLt _) (s.room _)⟩

lemma increasing {x y : s.Item} (h : x.1 < y.1) : s.rank x < s.rank y := by
  apply lt_of_lt_of_le _ (Nat.le_add_right (s.offset y.1) (s.place y.1 y.2).val)
  exact lt_of_lt_of_le (Nat.add_lt_add_left (s.place x.1 x.2).isLt _) (s.next h)

lemma rank_inj : Function.Injective s.rank := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have eq : i = j := le_antisymm (le_of_not_gt (fun e => h.le.not_gt (s.increasing e)))
    (le_of_not_gt (fun e => h.ge.not_gt (s.increasing e)))
  subst j
  have e : s.place i x = s.place i y := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  rw [(s.place i).injective e]

def ordinal : s.Item ≃ Fin (R*U) :=
  ofBijective s.rank ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨s.rank_inj,by simp [Item,s.total]⟩)

def rankPair : s.Item ≃ Fin R × Fin U := s.ordinal.trans finProdFinEquiv.symm

def residue (i : Fin N) (x : s.row i) := (s.rankPair ⟨i,x⟩).2

lemma mod_eq (i : Fin N) (x : s.row i) :
    (s.residue i x).val = (s.offset i + (s.place i x).val)%U := rfl

lemma injective (i : Fin N) : Function.Injective (s.residue i) := by
  intro x y eq
  have h := congrArg Fin.val eq
  rw [s.mod_eq,s.mod_eq] at h
  have m : (s.place i x).val ≡ (s.place i y).val [MOD U] :=
    Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) h
  have e : (s.row i).card ≤ U := by simpa using card_le_univ (s.row i)
  exact (s.place i).injective (Fin.ext (m.eq_of_lt_of_lt
    ((s.place i x).isLt.trans_le e) ((s.place i y).isLt.trans_le e)))

end Selection
end Router
end AtgCheck.Feedback
