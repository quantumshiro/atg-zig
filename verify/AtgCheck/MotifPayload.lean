import AtgCheck.MotifPorts

/-! Realize every ordered decomposition in the same public field.
The payload address is a sum of preceding widths followed by the
offset in the selected template. -/
noncomputable section
namespace AtgCheck.Motif.Select
open Finset
open scoped Classical
variable {K : Type} [Fintype K] [DecidableEq K] {r : ℕ}

abbrev Orders (r : ℕ) (m : K → ℕ) := {w : Fin r → K // Histogram.counts w = m}
abbrev Bits (n : ℕ) := Fin n → Bool

variable (m : K → ℕ) (d : K → Fin 8 → ℕ) (c : Histogram.Code K)

def headSize := Histogram.sum (fun i => (c.word i).length) m
def fieldSize (e : Fin 8) := Histogram.sum (fun i => d i e) m

lemma head_length (w : Orders r m) :
    (c.pack (List.ofFn w.val)).length = headSize m c := by
  unfold Histogram.Code.pack headSize
  rw [List.length_flatMap,List.map_ofFn,List.sum_ofFn]
  have h := Histogram.recover w.val (fun i => (c.word i).length)
  rw [w.property] at h
  exact h.symm

def codes (r : ℕ) : Orders r m ↪ Bits (headSize m c) where
  toFun w i := (c.pack (List.ofFn w.val))[i.val]'(by rw [head_length];exact i.isLt)
  inj' := by
    intro a b h
    refine Subtype.ext (List.ofFn_injective (c.injective ?_))
    apply List.ext_getElem
    · rw [head_length,head_length]
    · intro i hi _
      exact congrFun h ⟨i,by rwa [← head_length m c a]⟩

lemma packed (w : Orders r m) (e : Fin 8) : ∑ j, d (w.val j) e = fieldSize m d e := by
  unfold fieldSize
  have h := Histogram.recover w.val (fun i => d i e)
  rw [w.property] at h
  exact h.symm

def addr (w : Orders r m) (e : Fin 8) :
    (Σ i, Fin (d (w.val i) e)) ≃ Fin (fieldSize m d e) :=
  finSigmaFinEquiv.trans (finCongr (packed m d w e))

lemma offset (w : Orders r m) (e : Fin 8) (i : Fin r) (b : Fin (d (w.val i) e)) :
    (addr m d w e ⟨i,b⟩).val =
      (∑ j : Fin i.val, d (w.val (Fin.castLE i.isLt.le j)) e) + b.val := by
  simp [addr]

abbrev Chunk (d : K → Fin 8 → ℕ) (k : K) := ∀ e, Bits (d k e)
abbrev Payload := ∀ e, Bits (fieldSize m d e)

def split (w : Orders r m) :
    Payload m d ≃ (∀ i, Chunk d (w.val i)) :=
  (Equiv.piCongrRight fun e => ((addr m d w e).symm.arrowCongr (Equiv.refl Bool)).trans
    (Equiv.piCurry (fun _ _ => Bool))).trans
    (Equiv.piComm fun e i => Bits (d (w.val i) e))

theorem read (w : Orders r m) (x : Payload m d) (i : Fin r) (e : Fin 8)
    (b : Fin (d (w.val i) e)) :
    split m d w x i e b = x e (addr m d w e ⟨i,b⟩) := rfl

end AtgCheck.Motif.Select
