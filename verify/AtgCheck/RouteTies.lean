import AtgCheck.RouteConsult

/-! The read specification ties variables by the addresses available
to each block. We recover a read plus UV at every assignment, and an
identity with zero correction at each inserted reset. -/
noncomputable section
namespace AtgCheck.Route
open scoped Classical
open Finset Radix Event AtgCheck.Circuit
variable {J K A I X V : Type}

namespace Bank
variable (B : Bank J K)

abbrev Tick (A V X : Type) := Event (Cell J) (B.Store A) V X
abbrev Program (A V X : Type) := Schedule (Cell J) (B.Store A) V X
abbrev Product (A V X : Type) := Scheme (B.Store A) V X
abbrev Table (A V : Type) := K × A → K × A → B.Controls → B.Followers → V

def specialize (table : Option (B.Table A V)) (w : V → ℂ) : B.Blocks A :=
  match table with
  | none => fun _ _ _ _ => 1
  | some f => fun y x c d => w (f y x c d)

def Original (o : Operation) : Prop :=
  match o with
  | .resetF | .resetE => False
  | _ => True

variable [Fintype J]

/-- The two occurrences of a table entry have literally the same
variable. It suffices to supply one variable per addressed entry. -/
def address (o : Operation) (T : B.Table A V) (y x : B.Store A) : Option V :=
  if y.1=x.1 ∧ o.allowed y.2.2 x.2.2 then
    if y.2.1=x.2.1 then some (T y.2.2 x.2.2 ((B.readC o).report x.1)
      ((B.readF o (x.1,x.2.2)).report x.2.1))
    else none
  else none

def Tied (e : B.Tick A V X) (o : Operation) (table : Option (B.Table A V)) : Prop :=
  match e.spec, table with
  | none,none => ¬ Original o
  | some g,some f => Original o ∧ g.read = B.address o f
  | _,_ => False

def correction (e : B.Tick A V X) (w : V → ℂ) :=
  match e.spec with
  | none => (0 : Matrix (B.Store A) (B.Store A) ℂ)
  | some g => g.extra w

lemma tied_block (o : Operation) (f : B.Table A V) (w : V → ℂ) (g : Gate (B.Store A) V X)
    (h : g.read = B.address o f) :
    (B.followers o (B.specialize (some f) w)).actual (B.splitF A) = Matrix.of (g.block w) := by
  ext y x
  rw [B.original,Matrix.of_apply,Gate.block,h,address]
  split_ifs <;> rfl

lemma identity_step (o : Operation) (h : ¬ Original o) (w : V → ℂ) :
    (B.followers o (B.specialize (A:=A) none w)).actual (B.splitF A) = 1 := by
  ext y x
  have gate : o.allowed y.2.2 x.2.2 ↔ y.2.2 = x.2.2 := by
    cases o <;> first | rfl | exact (h trivial).elim
  rw [B.original,Matrix.one_apply]
  split_ifs with a b c
  · rfl
  · exact (c (Prod.ext a.1 (Prod.ext b (gate.mp a.2)))).elim
  · subst x;exact (b rfl).elim
  · rfl
  · subst x;exact (a ⟨rfl,gate.mpr rfl⟩).elim
  rfl

lemma restored {e : B.Tick A V X} {o : Operation} {table : Option (B.Table A V)}
    (h : B.Tied e o table) (w : V → ℂ) :
    (B.followers o (B.specialize table w)).actual (B.splitF A) + B.correction e w =
      present w e := by
  unfold Tied at h
  rw [correction,present]
  cases spec : e.spec <;> rw [spec] at h <;> cases table
  · rw [B.identity_step o h,add_zero]
    dsimp only
    congr
    exact Subsingleton.elim ..
  · exact h.elim
  · exact h.elim
  rw [B.tied_block o _ w _ h.2]

variable [Fintype K] [Fintype A]

lemma rank {es : B.Program A V X} {s : ℝ} {e : B.Tick A V X}
    (h : ∀ g ∈ es.filterMap Event.spec, (g.rank:ℝ) ≤ allowance (B.Store A) s)
    (mem : e ∈ es) (w : V → ℂ) :
    ((B.correction e w).rank:ℝ) ≤ allowance (B.Store A) s := by
  rw [correction]
  cases spec : e.spec with
  | none =>
    rw [Matrix.rank_zero,Nat.cast_zero]
    unfold allowance
    have h : 0 ≤ s^3000 := Even.pow_nonneg (by decide) _
    positivity
  | some g =>
    exact (Nat.cast_le.mpr (g.rank_bound w)).trans
      (h _ (List.mem_filterMap.mpr ⟨_,mem,spec⟩))

end Bank
end AtgCheck.Route
