import AtgCheck.ProbeColors

/-! Counters for occupied slots. Each tile uses the next free place of its color. Both allocations are injective even though equal colors may repeat. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

namespace Colors
variable {D K L : ℕ} {B R : Type} [Fintype R] [NeZero D]

variable [LinearOrder R]

def before (f : R → B) (c : R → Fin D) (i : R) :=
  (slot f (f i) c (c i) univ).filter fun j => j < i

omit [NeZero D] in
lemma before_le {f : R → B} {c : R → Fin D} (h : Fits f c univ K) (i : R) :
    (before f c i).card < K := by
  refine lt_of_lt_of_le (card_lt_card ?_) (h (f i) (c i))
  refine ⟨filter_subset _ _,fun e => ?_⟩
  exact (lt_irrefl i) (mem_filter.mp (e (by simp [slot]))).2

omit [NeZero D] in
lemma before_lt {f : R → B} {c : R → Fin D} {i j : R} (h : f i = f j)
    (z : c i = c j) (lt : i < j) : (before f c i).card < (before f c j).card := by
  apply card_lt_card
  unfold before
  rw [← h,← z]
  refine ⟨?_,fun e => ?_⟩
  · intro k hk
    exact mem_filter.mpr ⟨(mem_filter.mp hk).1,lt_trans (mem_filter.mp hk).2 lt⟩
  · exact (lt_irrefl i) (mem_filter.mp (e (by simp [slot,lt]))).2

def place (f : R → B) (c : R → Fin D) (h : Fits f c univ K) (i : R) :
    B × Fin D × Fin K := (f i,c i,⟨(before f c i).card,before_le h i⟩)

omit [NeZero D] in
lemma distinct {f : R → B} {c : R → Fin D} {h : Fits f c univ K} :
    Function.Injective (place f c h) := by
  intro i j he
  have b : f i = f j := congrArg Prod.fst he
  have d : c i = c j := congrArg (fun t => t.2.1) he
  have e : (before f c i).card = (before f c j).card := congrArg (fun t => t.2.2.val) he
  rcases lt_trichotomy i j with lt|eq|gt
  · exact False.elim ((before_lt b d lt).ne e)
  · exact eq
  · exact False.elim ((before_lt b.symm d.symm gt).ne e.symm)

def paint (f g : R → B) (p : Pick R D) (K : ℕ) :=
  assign f g p K ((univ : Finset R).sort (· ≥ ·))

omit [NeZero D] [LinearOrder R] in
lemma load {f : R → B × Fin L} (h : Function.Injective f) :
    Load (fun i => (f i).1) L := by
  intro b
  refine le_trans (card_le_card_of_injOn (fun i => (f i).2) (fun _ _ => mem_univ _) ?_)
    (by simp)
  intro i a j c e
  exact h (Prod.ext ((mem_filter.mp a).2.trans (mem_filter.mp c).2.symm) e)

lemma paid (h : D*K = 4*L) (k : 0 < K) {f g : R → B} (a : Load f L) (b : Load g L)
    (p : Pick R D) :
    Fits f (paint f g p K) univ K ∧ Fits g (paint f g p K) univ K := by
  simpa [paint] using fit h k a b p _ (sort_nodup (univ : Finset R) (· ≥ ·))

end Colors

end AtgCheck.Probe
