import AtgCheck.TagRouteRam

/-! Physical delayed scans. An inserted gap and an inactive processor
slot both carry the address and stored word unchanged. Initial values
are zero, including when the first real address itself is zero. -/
namespace AtgCheck.TagRoute.Gaps
open AtgCheck.Feedback.Memory

structure Row (A D : Type) where
  address : A
  prior : D
  written : D
  gap : Bool := false
  inactive : Bool := false

variable {A D : Type} [LinearOrder A] [Zero A] [Zero D] {n : ℕ}

def live (x : Row A D) := !(x.gap || x.inactive)
def keep (x : Row A D) := if live x then some x else none

def next (x y : Row A D) :=
  y.prior = if x.address = y.address then x.written else 0

def scan (x : Row A D) : List (Row A D) → Prop
  | [] => True
  | y :: ys => (y.prior = if live y ∧ x.address = y.address then x.written else 0) ∧
    scan (if live y then y else x) ys

omit [Zero A] in
theorem erase (x : Row A D) (ys : List (Row A D)) :
    scan x ys ↔ (∀ y ∈ ys, live y = false → y.prior = 0) ∧
      (x :: ys.filterMap keep).IsChain next := by
  induction ys generalizing x with
  | nil => simp [scan]
  | cons y ys ih =>
    cases e : live y <;>
      simp [scan,ih,keep,e,List.isChain_cons_cons,next,and_left_comm,and_comm,and_assoc]

def start : Row A D := ⟨0,0,0,false,false⟩
def rows (a : Fin n → A) (before after : Fin n → D) (s : Order a) :=
  List.ofFn fun i => (⟨a (s.time i),before (s.time i),after (s.time i),false,false⟩ : Row A D)

theorem adjacent (a : Fin n → A) (before after : Fin n → D) (s : Order a) :
    (start :: rows a before after s).IsChain next ↔ s.Local before after := by
  rw [List.isChain_iff_getElem]
  constructor
  · intro f
    constructor
    · rintro ⟨i,hi⟩ e
      change i = 0 at e
      subst i
      simpa [rows,start,next] using f 0 (by simp [rows,hi])
    rintro ⟨i,hi⟩ ⟨j,hj⟩ e
    change j = i+1 at e
    subst j
    simpa [rows,next] using f (i+1) (by simp [rows,hj])
  intro h i hi
  have he : i < n := by simpa [rows] using hi
  cases i with
  | zero => simpa [rows,start,next] using h.1 ⟨0,he⟩ rfl
  | succ i =>
    simpa [rows,next] using h.2 ⟨i,by omega⟩ ⟨i+1,he⟩ rfl

theorem history_iff (a : Fin n → A) (before after : Fin n → D) (s : Order a)
    (ys : List (Row A D)) (sorted : ys.filterMap keep = rows a before after s) :
    scan start ys ↔ (∀ y ∈ ys, live y = false → y.prior = 0) ∧
      ∀ i, before i = history a after i.val (a i) := by
  rw [erase,sorted,adjacent,s.equivalent]


omit [Zero A] in
def check [DecidableEq D] (x : Row A D) : List (Row A D) → Bool
  | [] => true
  | y :: ys => decide (y.prior = if live y ∧ x.address = y.address then x.written else 0) &&
    check (if live y then y else x) ys

omit [Zero A] in
theorem checks [DecidableEq D] (x : Row A D) (ys : List (Row A D)) :
    check x ys = true ↔ scan x ys := by
  induction ys generalizing x with
  | nil => simp [check,scan]
  | cons y ys ih => simp only [check,Bool.and_eq_true,decide_eq_true_eq,ih,scan]

end AtgCheck.TagRoute.Gaps
