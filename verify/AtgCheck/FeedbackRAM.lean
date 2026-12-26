import AtgCheck.FeedbackSorting

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

/-! A deterministic one-access RAM with public row count. The input
includes the advice, the supplied controller bits, the public j₀ and
the canonical old witness. Guessing is finished before the first row.
Padding rows are ordinary deterministic transitions. -/

structure RAM (S A D : Type) (b : ℕ) where
  initial : S
  address : Memory.Tick b → S → A
  step : Memory.Tick b → S → D → S × D

namespace RAM
open Memory
variable {S A D : Type} {b : ℕ} [Zero D]

abbrev Clock (b : ℕ) := Fin (2^b+1)
abbrev Trace (S A D : Type) (b : ℕ) := (Clock b → S) × (Tick b → D) × Memory.Log A D b

variable (r : RAM S A D b)

def execute (i : Tick b) (q : S × (A → D)) : S × (A → D) :=
  let a := r.address i q.1
  let z := r.step i q.1 (q.2 a)
  (z.1, fun p => if a=p then z.2 else q.2 p)

def run : Clock b → S × (A → D) :=
  Fin.induction (motive:=fun _ => S × (A → D)) (r.initial,fun _ => 0) r.execute

lemma start : r.run 0 = (r.initial,fun _ => 0) := by
  rw [run]
  exact Fin.induction_zero ..

lemma next (i : Tick b) : r.run i.succ = r.execute i (r.run i.castSucc) :=
  Fin.induction_succ (motive:=fun _ => S × (A → D)) _ _ _

def addr (u : Clock b → S) (i : Tick b) := r.address i (u i.castSucc)

def written (u : Clock b → S) (v : Tick b → D) (i : Tick b) :=
  (r.step i (u i.castSucc) (v i)).2

def states (i : Clock b) := (r.run i).1
def reads (i : Tick b) := (r.run i.castSucc).2 (r.addr r.states i)

variable [LinearOrder A] [LinearOrder D]

def record : Trace S A D b :=
  (r.states,r.reads,Batcher.logbook (rows (r.addr r.states) r.reads (r.written r.states r.reads)))

def verifies (t : Trace S A D b) :=
  t.1 0 = r.initial ∧
  (∀ i : Tick b, t.1 i.succ = (r.step i (t.1 i.castSucc) (t.2.1 i)).1) ∧
  valid (r.addr t.1) t.2.1 (r.written t.1 t.2.1) t.2.2

omit [LinearOrder A] [LinearOrder D] in
theorem stored (i : Clock b) :
    history (r.addr r.states) (r.written r.states r.reads) i.val = (r.run i).2 := by
  induction i using Fin.induction with
  | zero => rw [r.start]; rfl
  | succ i ih =>
    funext p
    rw [Fin.val_succ, history,r.next]
    simp only [dif_pos i.isLt,Fin.val_castSucc] at ih ⊢
    rw [ih]
    rfl

theorem complete : r.verifies r.record := by
  refine ⟨congrArg Prod.fst r.start,fun i => ?_,(valid_iff ..).mpr ⟨rfl,fun i => ?_⟩⟩
  · change (r.run i.succ).1 = _
    rw [r.next]
    rfl
  change r.reads i = history (r.addr r.states) (r.written r.states r.reads)
    i.castSucc.val (r.addr r.states i)
  rw [r.stored]
  rfl

theorem sound {t : Trace S A D b} (h : r.verifies t) : t = r.record := by
  obtain ⟨u,v,w⟩ := t
  obtain ⟨init,step,tail⟩ := h
  obtain ⟨hw,read⟩ := (valid_iff ..).mp tail
  change w = Batcher.logbook (rows (r.addr u) v (r.written u v)) at hw
  change ∀ i, v i = history (r.addr u) (r.written u v) i.val (r.addr u i) at read
  change u 0 = r.initial at init
  change ∀ i : Tick b, u i.succ = (r.step i (u i.castSucc) (v i)).1 at step
  have eq (i : Clock b) : (u i,history (r.addr u) (r.written u v) i.val) = r.run i := by
    induction i using Fin.induction with
    | zero => rw [r.start,init];rfl
    | succ i ih =>
      rw [r.next,←ih,step,Fin.val_succ,history]
      apply Prod.ext
      · rw [read i];rfl
      funext p
      simp only [dif_pos i.isLt,execute,addr,written,Fin.val_castSucc]
      rw [read i]
      congr 1
  have hu : u = r.states := funext fun i => congrArg Prod.fst (eq i)
  subst u
  have hv : v = r.reads := by
    funext i
    rw [read]
    exact congrFun (congrArg Prod.snd (eq i.castSucc)) _
  subst v w
  rfl

theorem unique : ∃! t, r.verifies t := ⟨r.record,r.complete,fun _ h => r.sound h⟩

end RAM
end AtgCheck.Feedback
