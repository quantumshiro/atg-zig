import AtgCheck.FeedbackPadding

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

namespace Balance

namespace Messages
variable {T Q : ℕ}

/-! Global offsets use the fixed lexicographic factor order. -/

namespace Blocks
variable (b : Fin T → ℕ)

def offset (i : Fin T) := ∑ j ∈ Iio i, b j

lemma before (i : Fin T) : offset b i + b i = ∑ j ∈ insert i (Iio i), b j := by
  rw [sum_insert (by simp),add_comm]
  rfl

lemma next {i j : Fin T} (h : i < j) : offset b i + b i ≤ offset b j := by
  rw [before]
  exact sum_le_sum_of_subset fun k hk => mem_Iio.mpr
    ((mem_insert.mp hk).elim (fun e => e ▸ h) (fun e => (mem_Iio.mp e).trans h))

lemma room (i : Fin T) : offset b i + b i ≤ ∑ j, b j := by
  rw [before]
  exact sum_le_sum_of_subset (subset_univ _)

def rank (x : Σ i, Fin (b i)) : Fin (∑ j, b j) :=
  ⟨offset b x.1 + x.2.val,lt_of_lt_of_le (Nat.add_lt_add_left x.2.isLt _) (room b _)⟩

lemma increasing {x y : Σ i, Fin (b i)} (h : x.1 < y.1) : rank b x < rank b y := by
  apply lt_of_lt_of_le _ (Nat.le_add_right (offset b y.1) y.2.val)
  exact lt_of_lt_of_le (Nat.add_lt_add_left x.2.isLt _) (next b h)

lemma rank_inj : Function.Injective (rank b) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have eq : i = j := le_antisymm (le_of_not_gt (fun e => h.le.not_gt (increasing b e)))
    (le_of_not_gt (fun e => h.ge.not_gt (increasing b e)))
  subst j
  have e : x = y := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  rw [e]

def join : (Σ i, Fin (b i)) ≃ Fin (∑ j, b j) :=
  Equiv.ofBijective (rank b) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨rank_inj _,by simp⟩)

end Blocks

variable (m : Matrix T)

abbrev Raw := Σ i j, Fin (m i j)

def concat : Raw m ≃ Fin (total m) :=
  (Equiv.sigmaCongrRight fun i => Blocks.join (m i)).trans
    (Blocks.join (fun i => ∑ j, m i j))

def base (i j : Fin T) :=
  Blocks.offset (fun a => ∑ b, m a b) i + Blocks.offset (m i) j

lemma placed (i j : Fin T) (k : Fin (m i j)) :
    (concat m ⟨i,j,k⟩).val = base m i j + k.val := by
  rw [base,Nat.add_assoc]
  rfl

lemma aligned_base (Q : ℕ) (i j : Fin T) : Q ∣ base (packed Q m) i j :=
  dvd_add (dvd_sum (fun _ _ => dvd_sum (fun _ _ => aligned _ _)))
    (dvd_sum fun _ _ => aligned _ _)

def padded (q : 0 < Q) (x : Raw m) : Raw (packed Q m) :=
  ⟨x.1,x.2.1,Fin.castLE (bounds q _).1 x.2.2⟩

lemma padded_inj (q : 0 < Q) : Function.Injective (padded m q) := by
  rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ e
  have a : i = i' := congrArg Sigma.fst e
  subst i'
  have b : j = j' := congrArg (fun x : Raw (packed Q m) => x.2.1) e
  subst j'
  have c : k = k' := Fin.ext (congrArg (fun x : Raw (packed Q m) => x.2.2.val) e)
  rw [c]

def embed (q : 0 < Q) : Raw m ↪ Fin (total (packed Q m)) :=
  (⟨padded m q,padded_inj m q⟩ : Raw m ↪ _).trans (concat (packed Q m)).toEmbedding

def pack {X B R : Type} [Fintype B] [Fintype R] (q : 0 < Q)
    (split : B ⊕ R ≃ Raw m) (read : X → R → Bool) : Pack X (total (packed Q m)) where
  Bit := B
  Moved := R
  atBit := split.toEmbedding.trans (embed m q)
  read := read

end Messages
end Balance
end AtgCheck.Feedback
