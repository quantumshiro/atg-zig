import AtgCheck.HistogramCode

/-! Most-significant-bit first fields, and the class-relative serial
number of an indexed term even when neighboring tables coincide. -/
namespace AtgCheck.Histogram
open Finset

def fixed : ℕ → ℕ → List Bool
  | 0,_ => []
  | w+1,n => fixed w (n/2) ++ [decide (n%2=1)]

@[simp] theorem fixed_len (w n : ℕ) : (fixed w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [fixed,ih]

theorem fixed_unique {w i j : ℕ} (hi : i<2^w) (hj : j<2^w)
    (e : fixed w i = fixed w j) : i=j := by
  induction w generalizing i j with
  | zero => simp only [pow_zero] at hi hj; omega
  | succ w ih =>
    rw [pow_succ] at hi hj
    simp only [fixed] at e
    obtain ⟨eq,bit⟩ := List.append_inj e (by simp)
    have q := ih (i:=i/2) (j:=j/2) (by omega) (by omega) eq
    simp at bit
    omega

variable {n : ℕ} (t : Fin n → Class)

def before (q : Class) (i : Fin n) := univ.filter fun j => j < i ∧ t j = q
def rank (i : Fin n) := (before t (t i) i).card
def size (q : Class) := (univ.filter fun j => t j=q).card

theorem rank_lt (i : Fin n) : rank t i < size t (t i) := by
  refine card_lt_card ⟨?_,?_⟩
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.2⟩
  · intro h
    exact lt_irrefl i (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ i,rfl⟩))).2.1

lemma rank_grow {i j : Fin n} (eq : t i = t j) (lt : i < j) :
    rank t i < rank t j := by
  refine card_lt_card ⟨?_,?_⟩
  · intro k hk
    obtain ⟨m,h,q⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨m,h.trans lt,q.trans eq⟩
  · intro h
    exact lt_irrefl i (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ i,lt,eq⟩))).2.1

theorem rank_unique {i j : Fin n} (eq : t i = t j) (same : rank t i = rank t j) :
    i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact ((rank_grow t eq h).ne same).elim
  · exact h
  exact ((rank_grow t eq.symm h).ne same.symm).elim

def number (i : Fin n) : ℕ := match t i with
  | .ordinary => rank t i
  | .high => size t .ordinary
  | .low => Nat.succ (size t .ordinary)

lemma top (i : Fin n) : number t i < size t .ordinary + 2 := by
  have h := rank_lt t i
  unfold number
  cases ti : t i <;> rw [ti] at h <;> dsimp <;> omega

lemma class_eq {i j : Fin n} (eq : number t i = number t j) : t i = t j := by
  have hi := rank_lt t i
  have hj := rank_lt t j
  unfold number at eq
  cases ti : t i <;> cases tj : t j <;> rw [ti] at hi <;> rw [tj] at hj <;>
    simp only [ti,tj] at eq <;> first | rfl | omega

end AtgCheck.Histogram
