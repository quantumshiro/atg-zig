import AtgCheck.FeedbackHistory

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

/-! Sorted adjacent-record checks are equivalent to chronological
memory semantics. A first access to each address reads zero. -/

namespace Memory

structure Order {A : Type} [LinearOrder A] {n : ℕ} (a : Fin n → A) where
  time : Equiv.Perm (Fin n)
  sorted : StrictMono (fun i => toLex (a (time i),time i))

namespace Order
variable {A D : Type} [LinearOrder A] [Zero D] {n : ℕ} {a : Fin n → A}
variable (s : Order a) (before after : Fin n → D)

theorem forward {i j : Fin n} (h : i < j) :
    a (s.time i) < a (s.time j) ∨
    a (s.time i) = a (s.time j) ∧ s.time i < s.time j :=
  Prod.Lex.lt_iff.mp (s.sorted h)

theorem earlier {t : Fin n} {i : Fin n} (h : t < s.time i) (e : a t = a (s.time i)) :
    s.time.symm t < i := by
  apply s.sorted.lt_iff_lt.mp
  apply Prod.Lex.lt_iff.mpr
  right
  simpa using And.intro e h

theorem later {t : Fin n} {i : Fin n} (h : s.time i < t) (e : a t = a (s.time i)) :
    i < s.time.symm t := by
  apply s.sorted.lt_iff_lt.mp
  apply Prod.Lex.lt_iff.mpr
  right
  simpa using And.intro e.symm h

theorem init {i : Fin n} (hi : i.val = 0) : history a after (s.time i).val (a (s.time i)) = 0 := by
  apply first
  intro t ht e
  have := s.earlier ht e
  omega

theorem next {i j : Fin n} (hij : j.val = i.val+1) :
    history a after (s.time j).val (a (s.time j)) =
      if a (s.time i) = a (s.time j) then after (s.time i) else 0 := by
  have h := s.forward (i:=i) (j:=j) (by omega)
  split
  next he =>
    have ht := (h.resolve_left he.ge.not_gt).2
    apply previous a after _ _ ht he
    intro t h₁ h₂ e
    have := s.earlier h₂ e
    have := s.later h₁ (e.trans he.symm)
    omega
  next he =>
    apply first
    intro t ht e
    have h1 := s.earlier ht e
    have h2 : s.time.symm t ≤ i := by omega
    have h3 := Prod.Lex.monotone_fst _ _ (s.sorted.monotone h2)
    change a (s.time (s.time.symm t)) ≤ a (s.time i) at h3
    rw [Equiv.apply_symm_apply,e] at h3
    exact he (le_antisymm (h.elim (fun lt => lt.le) (fun e => e.1.le)) h3)

def Local :=
  (∀ i : Fin n, i.val = 0 → before (s.time i) = 0) ∧
  ∀ i j : Fin n, j.val = i.val+1 → before (s.time j) =
    if a (s.time i) = a (s.time j) then after (s.time i) else 0

theorem equivalent : s.Local before after ↔
    ∀ i, before i = history a after i.val (a i) := by
  constructor
  · intro k t
    obtain ⟨j,rfl⟩ := s.time.surjective t
    by_cases h : j.val = 0
    · exact (k.1 j h).trans (s.init after h).symm
    let i : Fin n := ⟨j.val-1,by omega⟩
    have e : j.val = i.val+1 := by dsimp [i];omega
    exact (k.2 i j e).trans (s.next after e).symm
  intro h
  exact ⟨fun i e => (h _).trans (s.init after e),fun i j e => (h _).trans (s.next after e)⟩

end Order
end Memory
end AtgCheck.Feedback
