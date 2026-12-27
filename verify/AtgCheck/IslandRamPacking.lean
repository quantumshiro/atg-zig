import AtgCheck.IslandRamMessages

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! The positional map covers precisely the nonpadding positions,
including on a half-filled final word. -/

structure Packing (b n k : ℕ) where
  pad : Fin n → Fin b → Bool
  place : Fin k ≃ {p : Fin n × Fin b // pad p.1 p.2 = false}

namespace Packing
open Messages
variable {b n k : ℕ} (r : Packing b n k)
def bad (j : Fin n) := (Word.code (r.pad j)).val

def fill (w : Fin k → Bool) (j : Fin n) (i : Fin b) :=
  if h : r.pad j i = false then w (r.place.symm ⟨(j,i),h⟩) else false

theorem padded (w : Fin k → Bool) (j : Fin n) (i : Fin b) (h : r.pad j i = true) :
    r.fill w j i = false := by simp [fill,h]

theorem component (w : Fin k → Bool) (i : Fin k) :
    r.fill w (r.place i).1.1 (r.place i).1.2 = w i := by
  rw [fill,dif_pos (r.place i).2]
  exact congrArg w (r.place.symm_apply_apply i)

def encode (w : Fin k → Bool) : Row b r.bad :=
  fun j => ⟨Word.code (r.fill w j),(Word.valid _ _).mpr (r.padded w j)⟩

def words (x : Row b r.bad) (j : Fin n) := (Word.rank b).symm (x j).1

lemma words_eq (x : Row b r.bad) (j : Fin n) : Word.code (r.words x j) = (x j).1 :=
  (Word.rank b).apply_symm_apply _

lemma words_pad (x : Row b r.bad) (j : Fin n) :
    ∀ i, r.pad j i = true → r.words x j i = false := by
  apply (Word.valid ..).mp
  rw [words_eq]
  exact (x j).2

def decode (x : Row b r.bad) (i : Fin k) :=
  r.words x (r.place i).1.1 (r.place i).1.2

theorem left (w : Fin k → Bool) : r.decode (r.encode w) = w := by
  funext i
  have h (j) : r.words (r.encode w) j = r.fill w j :=
    Word.code_injective _ (r.words_eq _ _)
  rw [decode,h,component]

theorem right (x : Row b r.bad) : r.encode (r.decode x) = x := by
  funext j
  apply Subtype.ext
  change Word.code _ = _
  rw [← r.words_eq x j]
  apply congrArg Word.code
  funext i
  rw [fill]
  split
  · rename_i h
    let a : {p : Fin n × Fin b // r.pad p.1 p.2 = false} := ⟨(j,i),h⟩
    exact congrArg (fun y => r.words x y.val.1 y.val.2) (r.place.apply_symm_apply a)
  · exact (r.words_pad x j i (by cases h : r.pad j i <;> simp_all)).symm

def equiv : (Fin k → Bool) ≃ Row b r.bad := ⟨_,_,r.left,r.right⟩
def tape (w : Fin k → Bool) := slots (r.encode w)

def memory (m : Mem) (base : ℕ) (w : Fin k → Bool) : Mem :=
  store m base (fun j => (Word.code (r.fill w j)).val)

lemma loaded (m : Mem) (base : ℕ) (w : Fin k → Bool) (j : Fin n) :
    r.memory m base w (base+j.val) = (Word.code (r.fill w j)).val :=
  contains ..

lemma pin (m : Mem) (base : ℕ) (w : Fin k → Bool) (i : Fin k) :
    (r.memory m base w (base+(r.place i).1.1.val)).testBit (b-1-(r.place i).1.2.val) =
      w i := by rw [loaded,Word.read,component]

theorem exact {m : Mem} {base : ℕ} {a : Fin n → ℕ} (h : Fits m base a r.bad) :
    Exact b (emit base a r.bad) r.tape (fun _ => 1) (Has m) (fun w => Has (r.memory m base w)) :=
  (Messages.exact m base b h).pull r.equiv

end Packing
end AtgCheck.IslandRam
