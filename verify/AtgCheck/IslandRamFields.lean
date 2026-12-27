import AtgCheck.IslandRamSpans

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! Dynamic fragments and fixed pins share one big-endian index.
The fixed component is a constant in the base address. -/
inductive Piece
  | span (p : Span)
  | fixed (bits : List Bool)

namespace Fields
variable {b slot : ℕ} {m : Mem} {s : State}
def size : List Piece → ℕ
  | [] => 0
  | .fixed x :: xs => x.length + size xs
  | .span p :: xs => p.bits + size xs

def active : List Piece → Bool
  | [] => false
  | .fixed _ :: xs => active xs
  | .span _ :: _ => true

def constant : List Piece → ℕ
  | [] => 0
  | .fixed x :: xs => Word.binary x * 2^size xs + constant xs
  | .span _ :: xs => constant xs

def dynamic (m : Mem) : List Piece → ℕ
  | [] => 0
  | .fixed _ :: xs => dynamic m xs
  | .span p :: xs => p.read m * 2^size xs + dynamic m xs

def digits (m : Mem) : List Piece → List Bool
  | [] => []
  | .fixed x :: xs => x ++ digits m xs
  | .span p :: xs =>
    List.ofFn ((Word.rank p.bits).symm ⟨_,p.bound m⟩) ++ digits m xs

def Valid (b slot : ℕ) (m : Mem) : List Piece → Prop
  | [] => True
  | .fixed _ :: xs => Valid b slot m xs
  | .span p :: xs => p.Valid b slot m ∧ Valid b slot m xs

def code (b slot : ℕ) (used : Bool) : List Piece → List Act
  | [] => []
  | .fixed _ :: xs => code b slot used xs
  | .span p :: xs => p.chunk b slot (size xs) used ++ code b slot true xs

lemma length (m : Mem) (xs : List Piece) : (digits m xs).length = size xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [digits,size,ih]

lemma binary (m : Mem) (xs : List Piece) :
    Word.binary (digits m xs) = constant xs + dynamic m xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | fixed l =>
      rw [digits,Word.append,length,constant,dynamic,ih]
      omega
    | span p =>
      have eq : Word.binary (List.ofFn ((Word.rank p.bits).symm ⟨_,p.bound m⟩)) = p.read m :=
        congrArg Fin.val ((Word.rank p.bits).apply_symm_apply ⟨_,p.bound m⟩)
      rw [digits,Word.append,length,constant,dynamic,ih,eq]
      omega

lemma bound (m : Mem) (xs : List Piece) :
    constant xs + dynamic m xs < 2^size xs := by
  rw [←binary,←length m xs]
  exact Word.bound _

lemma append (p : Span) (w t : ℕ) :
    (w <<< (p.bits+t) ||| p.read m <<< t) = (w*2^p.bits + p.read m) <<< t := by
  rw [Nat.shiftLeft_add,←Nat.shiftLeft_or_distrib,
    ←Nat.shiftLeft_add_eq_or_of_lt (p.bound m),Nat.shiftLeft_eq w]

theorem assembled (xs : List Piece) (h : Valid b slot m xs)
    (k : size xs ≤ b) (r : Stable slot m s) (used : Bool)
    (q : ℕ) (old : (if used then s.acc else 0) = q <<< size xs) :
    Stable slot m (state b s (code b slot used xs)) ∧
    weight b s (code b slot used xs) = 1 ∧
    (if used || active xs then (state b s (code b slot used xs)).acc else 0) =
      q <<< size xs + dynamic m xs := by
  induction xs generalizing used q s with
  | nil => simpa [code,state,size,active,weight,dynamic,r] using old
  | cons x xs ih =>
    cases x with
    | fixed l =>
      have u : size xs ≤ b := by rw [size] at k;omega
      rw [size,Nat.shiftLeft_add] at old
      rw [code,active,dynamic,size,Nat.shiftLeft_add]
      exact ih h u r used _ old
    | span p =>
      rw [size] at k old
      obtain ⟨safe,v,w⟩ := p.chunk_value h.1 r k used
      rw [old,append] at v
      have j := ih h.2 (by omega) safe true (q*2^p.bits + p.read m) v
      rw [code,state_append,weight_append,w,one_mul,active,dynamic,size]
      refine ⟨j.1,j.2.1,?_⟩
      rw [Bool.or_true,if_pos rfl]
      refine j.2.2.trans ?_
      simp only [Nat.shiftLeft_eq,pow_add]
      ring

theorem result (xs : List Piece) (h : Valid b slot m xs) (k : size xs ≤ b)
    (r : Stable slot m s) :
    Stable slot m (state b s (code b slot false xs)) ∧
    weight b s (code b slot false xs) = 1 ∧
    (if active xs then (state b s (code b slot false xs)).acc else 0) = dynamic m xs := by
  simpa using assembled xs h k r false 0 (by simp)

end Fields
end AtgCheck.IslandRam
