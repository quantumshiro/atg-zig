import AtgCheck.TagOrder
import AtgCheck.FeedbackRAM

/-! The large-word verifier in §11 can use stable tagged sorts
instead of a log of every comparator. Memory initialization and
padding are ordinary deterministic steps of the processor. -/
noncomputable section
namespace AtgCheck.Tag
open Feedback Feedback.Memory Column Finset
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open scoped Classical

variable {A S D : Type} {b : ℕ} [LinearOrder A] [LinearOrder D]
variable (a : Tick b → A) (x y : Tick b → D)

theorem row_sort : (ordered (rows a x y)).2 = Memory.last a x y := by
  refine (ordered_sorts _).unique ⟨⟨(order a x y).time,fun i => row_at a x y i⟩,?_⟩
  exact Batcher.sort_monotone _ _

variable [Zero D]

theorem memory : adjacent (ordered (rows a x y)).2 ↔
    ∀ i, x i = history a y i.val (a i) := by
  rw [row_sort,Memory.final]

abbrev Evidence (S A D : Type) (b : ℕ) :=
  (RAM.Clock b → S) × (Tick b → D) × Guess (Row A D b) (2^b)

variable (r : RAM S A D b)
def record : Evidence S A D b :=
  (r.states,r.reads,ordered (rows (r.addr r.states) r.reads (r.written r.states r.reads)))

def localCheck (t : Evidence S A D b) :=
  t.1 0 = r.initial ∧
  (∀ i : Tick b, t.1 i.succ = (r.step i (t.1 i.castSucc) (t.2.1 i)).1) ∧
  Ordered (rows (r.addr t.1) t.2.1 (r.written t.1 t.2.1)) t.2.2 ∧
  adjacent t.2.2.2

theorem checked (t : Evidence S A D b) : localCheck r t ↔ t = record r := by
  rcases t with ⟨u,v,w⟩
  constructor
  · rintro ⟨init,step,ord,adj⟩
    change Ordered (rows (r.addr u) v (r.written u v)) w at ord
    obtain rfl := (ordered_iff _ _).mp ord
    have mem := (memory _ _ _).mp adj
    have e := r.sound (t:=(u,v,Batcher.logbook (rows (r.addr u) v (r.written u v))))
      ⟨init,step,(valid_iff ..).mpr ⟨rfl,mem⟩⟩
    have hu : u = r.states := congrArg Prod.fst e
    have hv : v = r.reads := congrArg (fun p => p.2.1) e
    subst u v
    rfl
  · intro e
    rw [e]
    obtain ⟨init,step,tail⟩ := r.complete
    exact ⟨init,step,(ordered_iff ..).mpr rfl,(memory ..).mpr ((valid_iff ..).mp tail).2⟩

theorem unique : ∃! t, localCheck r t :=
  ⟨record r,(checked r _).mpr rfl,fun t => (checked r t).mp⟩

theorem signed [Fintype S] [Fintype A] [Fintype D] (sign : S → ℤ) :
    ∑ t, (if localCheck r t then sign (t.1 (Fin.last _)) else 0) =
      sign (r.states (Fin.last _)) := by
  rw [Fintype.sum_eq_single (record r)]
  · rw [if_pos ((checked _ _).mpr rfl)]
    rfl
  exact fun t h => if_neg (fun v => h ((checked r t).mp v))

end AtgCheck.Tag
