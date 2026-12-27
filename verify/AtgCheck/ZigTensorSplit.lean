import AtgCheck.ZigTensorIndex

/-! A split of the local digits into a left and a right axis.
Site-wise products pair two arbitrary axes. A flattening uses a
singleton on the unselected side at each site. Both source loops
can thus use the same reverse-index proof. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
namespace Split
variable {xs ys ds es cs : List ℕ}

structure Site where
  width : ℕ
  height : ℕ
  x : ℕ
  y : ℕ
  left : x < width
  right : y < height

namespace Site

def radix (a : Site) := a.width * a.height
def digit (a : Site) := a.x * a.height + a.y

theorem positive (a : Site) : 0 < a.height := Nat.zero_le _ |>.trans_lt a.right

theorem bound (a : Site) : a.digit < a.radix := by
  change a.x*a.height+a.y < a.width*a.height
  have lo := Nat.add_lt_add_left a.right (a.x*a.height)
  rw [← Nat.succ_mul] at lo
  exact lo.trans_le (Nat.mul_le_mul_right _ a.left)

theorem radix_pos (a : Site) : 0 < a.radix := Nat.zero_le _ |>.trans_lt a.bound

theorem div (a : Site) : a.digit / a.height = a.x := by
  rw [digit,Nat.mul_comm a.x,Nat.mul_add_div a.positive,Nat.div_eq_of_lt a.right,Nat.add_zero]

theorem mod (a : Site) : a.digit % a.height = a.y := by
  rw [digit,Nat.mul_comm a.x,Nat.mul_add_mod,Nat.mod_eq_of_lt a.right]

def split (d e i : ℕ) (h : i < d*e) : Site :=
  let he := Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt h)
  ⟨d,e,i/e,i%e,(Nat.div_lt_iff_lt_mul he).mpr h,Nat.mod_lt _ he⟩

@[simp] theorem digit_split (d e i : ℕ) (h : i < d*e) : (split d e i h).digit = i :=
  Nat.div_add_mod' _ _

end Site

def dims (a : List Site) := a.map Site.radix
def left (a : List Site) := a.map Site.width
def right (a : List Site) := a.map Site.height
def digits (a : List Site) := a.map Site.digit
def xs' (a : List Site) := a.map Site.x
def ys' (a : List Site) := a.map Site.y
def input (a : List Site) := position (dims a) (digits a)
def row (a : List Site) := position (left a) (xs' a)
def col (a : List Site) := position (right a) (ys' a)

theorem valid (a : List Site) : Digits (dims a) (digits a) := by
  induction a with
  | nil => exact .nil
  | cons s _ ih => exact .cons s.bound ih

theorem valid_left (a : List Site) : Digits (left a) (xs' a) := by
  induction a with
  | nil => exact .nil
  | cons s _ ih => exact .cons s.left ih

theorem valid_right (a : List Site) : Digits (right a) (ys' a) := by
  induction a with
  | nil => exact .nil
  | cons s _ ih => exact .cons s.right ih

theorem total (a : List Site) : (dims a).prod = (left a).prod*(right a).prod := by
  induction a with
  | nil => rfl
  | cons s a ih =>
    change s.radix * (dims a).prod = (s.width * (left a).prod) * (s.height * (right a).prod)
    rw [ih,Site.radix]
    ac_rfl

theorem pair (a : List Site) : dims a = List.zipWith (· * ·) (left a) (right a) := by
  induction a with
  | nil => rfl
  | cons s a ih => exact congrArg (s.radix :: ·) ih

theorem project_left (a : List Site) :
    List.zipWith (· / ·) (digits a) (right a) = xs' a := by
  induction a with
  | nil => rfl
  | cons s a ih =>
    change s.digit / s.height :: _ = s.x :: _
    rw [s.div]
    exact congrArg (s.x :: ·) ih

theorem project_right (a : List Site) :
    List.zipWith (· % ·) (digits a) (right a) = ys' a := by
  induction a with
  | nil => rfl
  | cons s a ih =>
    change s.digit % s.height :: _ = s.y :: _
    rw [s.mod]
    exact congrArg (s.y :: ·) ih

theorem of_digits (same : ds.length = es.length)
    (a : Digits (List.zipWith (· * ·) ds es) cs) :
    ∃ t : List Site, left t = ds ∧ right t = es ∧ digits t = cs := by
  induction ds generalizing es cs with
  | nil =>
    cases es with
    | nil => cases a; exact ⟨[],rfl,rfl,rfl⟩
    | cons => simp at same
  | cons d ds ih =>
    cases es with
    | nil => simp at same
    | cons e es =>
      cases a with
      | @cons _ i _ cs h a =>
        obtain ⟨t,rfl,rfl,rfl⟩ := ih (Nat.succ.inj same) a
        refine ⟨Site.split d e i h::t,rfl,rfl,?_⟩
        exact congrArg (· :: digits t) (Site.digit_split ..)

end Split
end AtgCheck.Zig.Dense
