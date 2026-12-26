import AtgCheck.FeedbackPack

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

/-! One access per row. Each row records the word after the access.
For a read this is the same word. Initial data are ordinary writes
starting from zero. -/

namespace Memory
variable {n : ℕ} {A D : Type} [Zero D]

def history (a : Fin n → A) (after : Fin n → D) : ℕ → A → D
  | 0 => fun _ => 0
  | i+1 => fun x =>
    if h : i < n then
      if a ⟨i,h⟩ = x then after ⟨i,h⟩ else history a after i x
    else history a after i x

variable (a : Fin n → A) (after : Fin n → D) {i j : ℕ} {x : A}

theorem idle (le : i ≤ j) (h : ∀ t : Fin n, i ≤ t.val → t.val < j → a t ≠ x) :
    history a after j x = history a after i x := by
  induction j, le using Nat.le_induction with
  | base => rfl
  | succ j le ih =>
    rw [history]
    have f := ih (fun t u v => h t u (by omega))
    split
    next hj => simp only [if_neg (h ⟨j,hj⟩ le (by simp)), f]
    exact f

theorem first (i : Fin n) (h : ∀ t, t < i → a t ≠ a i) :
    history a after i.val (a i) = 0 :=
  idle a after (Nat.zero_le _) (fun t _ ht => h t ht)

theorem previous (i j : Fin n) (hij : i < j) (same : a i = a j)
    (h : ∀ t, i < t → t < j → a t ≠ a j) :
    history a after j.val (a j) = after i := by
  rw [idle a after (i:=i.val+1) hij (fun t l u => h t l u),history]
  simp [same]

theorem determined {a' : Fin n → A} {after' : Fin n → D}
    (h : ∀ t : Fin n, t.val < i → a t = a' t ∧ after t = after' t) :
    history a after i = history a' after' i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    funext x
    rw [history,history,ih (fun t e => h t (by omega))]
    split
    next hi =>
      obtain ⟨e1,e2⟩ := h ⟨i,hi⟩ (by simp)
      rw [e1,e2]
    rfl

end Memory
end AtgCheck.Feedback
