import AtgCheck.FeedbackAdjacent

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

/-! Sorting the full access records with OpenAI's bitonic logbook.
The payload follows the (address,time) key. Time is unique, so a
comparison never needs the read and write values to resolve a tie. -/

namespace Memory
open Batcher

abbrev Tick (b : ℕ) := Fin (2^b)
abbrev Row (A D : Type) (b : ℕ) := (A ×ₗ Tick b) ×ₗ (D ×ₗ D)
abbrev Log (A D : Type) (b : ℕ) := Fin ((layers b).length + 1) → Wires b (Row A D b)

variable {A D : Type} {b : ℕ}

def address (r : Row A D b) := (ofLex (ofLex r).1).1
def time (r : Row A D b) := (ofLex (ofLex r).1).2
def read (r : Row A D b) := (ofLex (ofLex r).2).1
def write (r : Row A D b) := (ofLex (ofLex r).2).2

variable [LinearOrder A] [LinearOrder D]

def adjacent [Zero D] (v : Wires b (Row A D b)) :=
  (∀ i, i.val = 0 → read (v i) = 0) ∧
  ∀ i j, j.val = i.val+1 → read (v j) =
    if address (v i) = address (v j) then write (v i) else 0

variable (a : Tick b → A) (x y : Tick b → D)

def rows (i : Tick b) : Row A D b := toLex (toLex (a i,i),toLex (x i,y i))

def last := Batcher.sort b true (rows a x y)

lemma row_at (i : Tick b) :
    last a x y i = rows a x y (time (last a x y i)) := by
  have h := Batcher.sort_perm b true (rows a x y)
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp (h.mem_iff.mp (List.mem_ofFn.mpr
    ⟨i,rfl⟩ : last a x y i ∈ List.ofFn (last a x y)))
  change rows a x y j = last a x y i at hj
  rw [←hj]
  rfl

lemma onto : Function.Surjective (fun i => time (last a x y i)) := by
  intro i
  have h := Batcher.sort_perm b true (rows a x y)
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp (h.mem_iff.mpr (List.mem_ofFn.mpr
    ⟨i,rfl⟩ : rows a x y i ∈ List.ofFn (rows a x y)))
  exact ⟨j,congrArg time hj⟩

def order : Order a := by
  let f (i : Tick b) := time (last a x y i)
  let p := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨onto a x y,rfl⟩)
  refine ⟨p,fun i j hij => ?_⟩
  have e : (ofLex (last a x y i)).1 ≤ (ofLex (last a x y j)).1 :=
    Prod.Lex.monotone_fst _ _ (Batcher.sort_monotone _ _ hij.le)
  rw [row_at a x y i,row_at a x y j] at e
  exact lt_of_le_of_ne e (fun h => hij.ne (p.injective (congrArg (fun v => (ofLex v).2) h)))

variable [Zero D]

theorem final : adjacent (last a x y) ↔ ∀ i, x i = history a y i.val (a i) := by
  rw [←(order a x y).equivalent x y]
  have hh (i) : last a x y i = rows a x y ((order a x y).time i) := row_at a x y i
  rw [adjacent,Order.Local]
  simp only [hh]
  rfl

def valid (v : Log A D b) :=
  (v 0 = rows a x y ∧ ∀ i : Fin (layers b).length,
    v i.succ = advance (v i.castSucc) ((layers b).get i)) ∧ adjacent (v (Fin.last _))

theorem valid_iff (v : Log A D b) : valid a x y v ↔
    v = logbook (rows a x y) ∧ ∀ i, x i = history a y i.val (a i) := by
  rw [valid,←eq_logbook_iff]
  exact and_congr_right fun h => by rw [h,logbook_last]; exact final a x y

end Memory
end AtgCheck.Feedback
