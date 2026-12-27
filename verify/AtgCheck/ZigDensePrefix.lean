import AtgCheck.ZigMatrixEquality
import AtgCheck.ZigMatrixFinish

/-! Checked pointwise arithmetic and the processed prefix of an
output slice. The prefix rule is independent of the input shapes
and the order of pointer and value captures. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {d e : Mat} {u l : ℕ} {x : K}
variable {rep : K → R → Prop} {a b : R} {X Y : ℕ → ℕ → R} {g : Heap K}

def CheckedErrors (allow : Stop → Prop) : Prop :=
  ∀ e, allow e → ∃ fault, e = .err fault

theorem no_errors : CheckedErrors Family.Never := fun _ h => False.elim h

theorem overflow_errors : CheckedErrors Family.Overflow :=
  fun _ h => ⟨.overflow,h⟩

theorem division_errors {allow : Stop → Prop} (ha : CheckedErrors allow) :
    CheckedErrors (Family.DivisionError allow) := by
  rintro e (h|h)
  · exact ha e h
  exact ⟨.nonExactDivision,h⟩

theorem classify {allow : Stop → Prop} {out : Result K} (ha : CheckedErrors allow)
    (good : Family.Good allow rep out a) :
    (∃ x, out = .ok x ∧ rep x a) ∨ (∃ e, out = .error (.err e) ∧ allow (.err e)) := by
  cases ho : out with
  | ok x => exact Or.inl ⟨x,rfl,good.success ho⟩
  | error e =>
    obtain ⟨fault,rfl⟩ := ha e (good.failure ho)
    exact Or.inr ⟨fault,rfl,good.failure ho⟩

def Prefix (rep : K → R → Prop) (h : Heap K) (v : Span) (Z : ℕ → R) (n : ℕ) : Prop :=
  ∀ i < n, Cell rep h v i (Z i)

namespace Prefix
variable {Z : ℕ → R}

theorem empty (rep : K → R → Prop) (h : Heap K) (v : Span) (Z : ℕ → R) :
    Prefix rep h v Z 0 := fun _ h => (Nat.not_lt_zero _ h).elim

theorem put (c : Prefix rep h v Z n) (hv : h.valid .element v = true)
    (hn : n < v.len) (hx : rep x (Z n)) :
    Prefix rep (h.put v n x) v Z (n+1) := by
  intro j hj
  by_cases he : j = n
  · subst j
    exact Cell.at_put hv hn hx
  exact (c j (by omega)).away he x

theorem entries (c : Prefix rep h d.data Z n) (hd : d.Valid p h) (len : d.data.len = n)
    (he : ∀ i j, i < d.rows → j < d.cols → Z (d.slot i j) = X i j) :
    Mat.Entries rep h d X := by
  intro i j hi hj
  rw [← he i j hi hj]
  exact c _ ((hd.bound hi hj).trans_eq len)

end Prefix

namespace Mtx

theorem Stopped.make {e : Fault} {allow : Stop → Prop} (q : Ready p h g owner m n d)
    (he : allow (.err e)) : Stopped p h owner m n d allow g (.err e) :=
  ⟨q,he,e,rfl⟩

end Mtx
end AtgCheck.Zig.Dense
