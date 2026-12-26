import AtgCheck.FeedbackPacking

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

namespace Balance

namespace Messages
variable {T pw Q limit : ℕ}

/-! Count aligned intervals as single units. Both copies start
in disjoint slices of a single tape and are routed into fixed-size
buckets. All slots outside the two slices are forced to zero. -/

variable (m : Matrix T)

abbrev Port (i : Fin T) := (Σ j, Fin (m i j)) ⊕ (Σ j, Fin (m j i))
abbrev Copies := Raw m ⊕ Raw m

def ends : Copies m ≃ Σ i, Port m i where
  toFun
    | .inl ⟨i,j,k⟩ => ⟨i,.inl ⟨j,k⟩⟩
    | .inr ⟨i,j,k⟩ => ⟨j,.inr ⟨i,k⟩⟩
  invFun
    | ⟨i,.inl ⟨j,k⟩⟩ => .inl ⟨i,j,k⟩
    | ⟨i,.inr ⟨j,k⟩⟩ => .inr ⟨j,i,k⟩
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨i,u|v⟩ <;> rfl

lemma ports (i : Fin T) : Fintype.card (Port m i) = incident m i := by
  simp [Port,incident,sum_add_distrib]

def place (room : ∀ i, incident m i ≤ pw) (i : Fin T) : Port m i ↪ Fin pw :=
  (Function.Embedding.nonempty_of_card_le (by rw [ports,Fintype.card_fin]; exact room i)).some

def target (room : ∀ i, incident m i ≤ pw) : Copies m ↪ Fin T × Fin pw :=
  (ends m).toEmbedding.trans ((Function.Embedding.sigmaMap (β':=fun _ => Fin pw)
    (Function.Embedding.refl _) (place m room)).trans (Equiv.sigmaEquivProd _ _).toEmbedding)

def source (t : Tape (total m)) : Copies m → Fin t.size :=
  Sum.elim (t.first ∘ concat m) (t.second ∘ concat m)

lemma source_inj (t : Tape (total m)) : Function.Injective (source m t) := by
  have a (x : Raw m) := (concat m x).isLt
  have b := t.room
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl ((concat m).injective (Fin.ext (congrArg (@Fin.val t.size) e)))
  · have q : (concat m i).val = t.capacity + (concat m j).val := congrArg Fin.val e
    specialize a i
    omega
  · have q : t.capacity + (concat m i).val = (concat m j).val := congrArg Fin.val e
    specialize a j
    omega
  exact congrArg Sum.inr ((concat m).injective (Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))))

theorem buckets (room : ∀ i, incident m i ≤ pw) (t : Tape (total m))
    (size : t.size = T*pw) :
    ∃ e : Fin t.size ≃ Fin T × Fin pw, ∀ i, e (source m t i) = target m room i := by
  let u := (Fin.castOrderIso size).toEquiv.trans finProdFinEquiv.symm
  obtain ⟨f,hf⟩ := Equiv.Perm.exists_extending_pair _ _
    (source_inj m t) (u.symm.injective.comp (target m room).injective)
  exact ⟨f.trans u,fun i => (congrArg u (hf i)).trans (u.apply_symm_apply _)⟩

def units (Q : ℕ) : Matrix T := fun i j => pad Q (m i j)/Q

theorem intervals (Q : ℕ) :
    total (units m Q)*Q = total (packed Q m) ∧
    ∀ i, incident (units m Q) i*Q = incident (packed Q m) i := by
  simp only [total,units,incident,sum_mul,add_mul,Nat.div_mul_cancel (aligned _ _),packed,
    implies_true,and_self]

end Messages
end Balance
end AtgCheck.Feedback
