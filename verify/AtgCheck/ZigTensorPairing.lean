import AtgCheck.ZigTensorProduct

/-! The local quotient and remainder maps give the inverse of a
bijection of whole coordinate products, including scalar formats.
No classical choice is needed for either map. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
namespace Split
variable {xs ys ds es cs : List ℕ}
variable {u t z : List Site} {a : Site}

def pack (xs es ys : List ℕ) := List.zipWith (· + ·) (List.zipWith (· * ·) xs es) ys

theorem pack_digits (z : List Site) :
    pack (xs' z) (right z) (ys' z) = digits z := by
  induction z with
  | nil => rfl
  | cons a z ih => exact congrArg (a.digit :: ·) ih

theorem of_parts (same : ds.length = es.length)
    (x : Digits ds xs) (y : Digits es ys) :
    ∃ z : List Site, left z = ds ∧ right z = es ∧ xs' z = xs ∧ ys' z = ys := by
  induction x generalizing es ys with
  | nil =>
    cases y with
    | nil => exact ⟨[],rfl,rfl,rfl,rfl⟩
    | cons => simp at same
  | @cons d i ds xs hi _ ih =>
    cases y with
    | nil => simp at same
    | @cons e j es ys hj y =>
      obtain ⟨z,rfl,rfl,rfl,rfl⟩ := ih (Nat.succ.inj same) y
      exact ⟨⟨d,e,i,j,hi,hj⟩::z,rfl,rfl,rfl,rfl⟩

theorem pack_valid (same : ds.length = es.length)
    (x : Digits ds xs) (y : Digits es ys) :
    Digits (Ten.paired ds es) (pack xs es ys) := by
  obtain ⟨z,rfl,rfl,rfl,rfl⟩ := of_parts same x y
  rw [Ten.pair_dims,pack_digits]
  exact valid z

theorem split_valid (same : ds.length = es.length) (x : Digits (Ten.paired ds es) cs) :
    Digits ds (List.zipWith (· / ·) cs es) ∧ Digits es (List.zipWith (· % ·) cs es) := by
  obtain ⟨z,rfl,rfl,rfl⟩ := of_digits same x
  rw [project_left,project_right]
  exact ⟨valid_left z,valid_right z⟩

end Split

namespace Coord
variable {xs ys ds es : List ℕ}

def pair (same : ds.length = es.length) (a : Coord ds × Coord es) :
    Coord (Ten.paired ds es) :=
  read (Split.pack_valid same (in_bounds a.1) (in_bounds a.2))

def split (same : ds.length = es.length) (a : Coord (Ten.paired ds es)) :
    Coord ds × Coord es :=
  ⟨read (Split.split_valid same (in_bounds a)).1,read (Split.split_valid same (in_bounds a)).2⟩

theorem digits_pair (same : ds.length = es.length) (a : Coord ds × Coord es) :
    digits (pair same a) = Split.pack (digits a.1) es (digits a.2) := digits_read _

theorem digits_fst (same : ds.length = es.length) (a : Coord (Ten.paired ds es)) :
    digits (split same a).1 = List.zipWith (· / ·) (digits a) es :=
  digits_read (Split.split_valid same (in_bounds a)).1

theorem digits_snd (same : ds.length = es.length) (a : Coord (Ten.paired ds es)) :
    digits (split same a).2 = List.zipWith (· % ·) (digits a) es :=
  digits_read (Split.split_valid same (in_bounds a)).2

theorem split_pair (same : ds.length = es.length) (a : Coord ds × Coord es) :
    split same (pair same a) = a := by
  obtain ⟨z,_,ey,ex,ez⟩ := Split.of_parts same (in_bounds a.1) (in_bounds a.2)
  apply Prod.ext <;> apply injective
  · rw [digits_fst,digits_pair,← ex,← ez,← ey,Split.pack_digits,Split.project_left]
  rw [digits_snd,digits_pair,← ex,← ez,← ey,Split.pack_digits,Split.project_right]

theorem pair_split (same : ds.length = es.length) (a : Coord (Ten.paired ds es)) :
    pair same (split same a) = a := by
  obtain ⟨z,_,ey,ex⟩ := Split.of_digits same (in_bounds a)
  apply injective
  rw [digits_pair,digits_fst,digits_snd,← ex,← ey,Split.project_left,Split.project_right,
    Split.pack_digits]

def pairing (same : ds.length = es.length) :
    Coord ds × Coord es ≃ Coord (Ten.paired ds es) :=
  ⟨pair same,split same,split_pair same,pair_split same⟩

end Coord
end AtgCheck.Zig.Dense
