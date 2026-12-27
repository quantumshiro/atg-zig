import AtgCheck.PlatformImage
import AtgCheck.PlatformSynthesis

/-! A family of displays with a real retained digit. Test three bits
of the supplied program and require every incoming tape bit to vanish.
An arbitrary tape permutation leaves exactly one contributing word. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Dispatch
open OAI.NumberTheory.Transcendence Tensor TensorRate TensorRate.Copy
open StageDescent StageDescent.Series Finset
open scoped Classical

variable {F : Type} {frame : Bundle F} {b : Budget} {n : ℕ} {D : ℕ → ℕ}
  {u : Board frame (b.controller n) ((h n)^2) (T n)}
  {y : Display u.Input frame.Index (V n) (D n)}

structure Sample (y : Display u.Input frame.Index (V n) (D n)) where
  pins : Fin 3 → Fin ((h n)^2)
  value : Word 3 → ℤ
  same : ∀ p x, y.graph p x = value (p.2.1 ∘ pins)

namespace Sample
def wordDisplay (u : Board frame (b.controller n) ((h n)^2) (T n))
    (d size : ℕ) (value : Word ((h n)^2) → ℤ) : Display u.Input frame.Index (V n) d :=
  Platform.Rig.scalar size (V n) d fun i _ =>
    if i.2.2 = (fun _ => false) then value i.2.1 else 0

theorem wordValue (u : Board frame (b.controller n) ((h n)^2) (T n))
    (d size : ℕ) (value : Word ((h n)^2) → ℤ) (p x) :
    (Display.graph (u:=u) (wordDisplay u d size value) p x) = value p.2.1 := by
    let f := wordDisplay u d size value
    let empty : Word (16*(b.controller n).limit) := fun _ => false
    have term (w : Word (16*(b.controller n).limit)) : f.contribution p w x =
        if w = empty then value p.2.1 else 0 := by
      have h := (f.integer p.2.2 (p.1.routed p.2.1 w) (p.1.perm x)).choose_spec
      apply Int.cast_injective (α:=ℝ)
      refine h.symm.trans ?_
      have iff : w ∘ p.1.transfer = empty ↔ w = empty := by
        constructor
        · intro e
          funext i
          obtain ⟨j,rfl⟩ := p.1.transfer.surjective i
          exact congrFun e j
        · rintro rfl
          rfl
      change ((if w ∘ p.1.transfer = empty then value p.2.1 else 0:ℤ):ℝ) = _
      by_cases e : w = empty
      · rw [if_pos (iff.mpr e),if_pos e]
      · rw [if_neg (mt iff.mp e),if_neg e]
    change f.graph p x = _
    erw [Display.graph,sum_eq_single empty]
    · rw [term,if_pos rfl]
    · intro w _ ne
      rw [term,if_neg ne]
    · intro no
      exfalso
      apply no
      refine (@Finset.mem_filter (Word p.1.tape.size) p.1.tape.valid
        (fun w => Classical.propDecidable _) _ _).mpr ?_
      exact ⟨mem_univ _,fun _ => rfl,fun _ _ _ => rfl⟩

def display (u : Board frame (b.controller n) ((h n)^2) (T n))
    (d size : ℕ) (pins : Fin 3 → Fin ((h n)^2)) (value : Word 3 → ℤ) :
    Display u.Input frame.Index (V n) d :=
  wordDisplay u d size (fun q => value (q ∘ pins))

def build (u : Board frame (b.controller n) ((h n)^2) (T n))
    (D : ℕ → ℕ) (size : ℕ) (pins : Fin 3 → Fin ((h n)^2)) (value : Word 3 → ℤ) :
    Sample (D:=D) (u:=u) (display u (D n) size pins value) where
  pins := pins
  value := value
  same := wordValue u (D n) size (fun q => value (q ∘ pins))

variable (s : Sample (D:=D) y) (adm : b.Admits n)
  (k : (binary y adm).Kept (b.E n))

def op : Link.Op u.pins where
  pins i := Fin.natAdd u.rails (Fin.castAdd u.bucket (s.pins i))
  rule w := if (Dyadic.number (fun (_ _ : Unit) => s.value w) n (b.z n)
    k.val.1.val () ()).toNat.testBit k.val.2.val then 1 else 0
  bounded _ := by split <;> norm_num

theorem test (p : y.Port) (x : frame.Index) (o : Output u) (i : Fin (T n))
    (w : Word o.length) :
    Link.test (op s adm k) (o.visible p.2.1 i x w) = if digit y adm k p x then 1 else 0 := by
  have h : o.visible p.2.1 i x w ∘ (op s adm k).pins = p.2.1 ∘ s.pins := by
    funext j
    change o.visible p.2.1 i x w (Fin.natAdd u.rails (Fin.castAdd u.bucket (s.pins j))) = _
    simp only [Output.visible,Board.localPins,Fin.append_right,Fin.append_left]
    rfl
  rw [Link.test,h]
  simp only [op,digit,Dyadic.number,s.same]
  rfl

end Sample
end AtgCheck.Feedback.Bridge.Dispatch
