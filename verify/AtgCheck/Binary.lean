import OAI.NumberTheory.HeckeWeil.Flats.Balance

/-! Kernel reflection for sparse signed binary expansions. Decisions
inspect integer exponents and sign bits. They never exponentiate a
rational with a potentially enormous exponent. -/
namespace AtgCheck.Binary
open OAI.NumberTheory.HeckeWeil.Flats

abbrev Digit := ℤ × Bool
abbrev Number := List Digit

def unit (x : Digit) : ℚ := if x.2 then -(2:ℚ)^x.1 else (2:ℚ)^x.1
def value : Number → ℚ
  | [] => 0
  | x::xs => unit x + value xs

def push (x : Digit) : Number → Number
  | [] => [x]
  | y::ys =>
    if x.1 < y.1 then x::y::ys
    else if y.1 < x.1 then y::push x ys
    else if x.2 = y.2 then push (x.1+1,x.2) ys
    else ys

def normalize : Number → Number
  | [] => []
  | x::xs => push x (normalize xs)

def neg (xs : Number) := xs.map fun x => (x.1,!x.2)
def shift (k : ℤ) (xs : Number) := xs.map fun x => (x.1+k,x.2)
def mult : Number → Number → Number
  | [], _ => []
  | x::xs, ys =>
    (if x.2 then neg (shift x.1 ys) else shift x.1 ys) ++ mult xs ys

@[simp] theorem append (xs ys : Number) : value (xs++ys) = value xs + value ys := by
  induction xs <;> simp [value, *,add_assoc]

theorem carry (x : Digit) : unit (x.1+1,x.2) = unit x + unit x := by
  simp only [unit,zpow_add₀ (by norm_num : (2:ℚ) ≠ 0),zpow_one]
  split <;> ring

theorem push_ok (x : Digit) (xs : Number) : value (push x xs) = unit x + value xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    rw [push]
    split
    · rfl
    · rename_i a
      split
      · rw [value,ih,value]; abel
      · rename_i b
        have eq : x.1 = y.1 := by omega
        split
        · rename_i c
          rw [ih,carry,value,Prod.ext eq c]; abel
        · rename_i c
          rw [value]
          simp only [unit,eq]
          cases hx : x.2 <;> cases hy : y.2 <;> simp_all

@[simp] theorem normalize_ok (xs : Number) : value (normalize xs) = value xs := by
  induction xs <;> simp [normalize,push_ok,value, *]

@[simp] theorem reverse (xs : Number) : value xs.reverse = value xs := by
  induction xs <;> simp [value, *,add_comm]

@[simp] theorem neg_ok (xs : Number) : value (neg xs) = - value xs := by
  induction xs with
  | nil => simp [neg,value]
  | cons x xs ih =>
    change unit (x.1,!x.2) + value (neg xs) = - (unit x + value xs)
    cases h : x.2 <;> simp [unit,h,ih] <;> ring

@[simp] theorem shift_ok (k : ℤ) (xs : Number) : value (shift k xs) = value xs * 2^k := by
  induction xs with
  | nil => simp [shift,value]
  | cons x xs ih =>
    change unit (x.1+k,x.2) + value (shift k xs) = (unit x + value xs)*2^k
    simp only [unit,ih,zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)]
    split <;> ring

@[simp] theorem mult_ok (xs ys : Number) : value (mult xs ys) = value xs * value ys := by
  induction xs with
  | nil => simp [mult,value]
  | cons x xs ih =>
    rw [mult,append,value,ih,unit]
    split <;> simp only [neg_ok,shift_ok] <;> ring

def below : ℤ → Number → Bool
  | _, [] => true
  | k, x::xs => decide (x.1 < k) && below x.1 xs

theorem below_ok (k : ℤ) (xs : Number) (h : below k xs) : |value xs| < 2^k := by
  induction xs generalizing k with
  | nil => simp only [value,abs_zero]; positivity
  | cons x xs ih =>
    simp only [below,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [value]
    apply (abs_add_le _ _).trans_lt
    have q : |unit x| = 2^x.1 := by unfold unit; split <;> simp [abs_of_pos (by positivity : (0:ℚ)<2^x.1)]
    rw [q]
    apply (add_lt_add_right (ih x.1 h.2) _).trans_le
    rw [← mul_two,← zpow_add_one₀ (by norm_num : (2:ℚ) ≠ 0)]
    exact pow2_zmono (by omega)

def nonpos : Number → Bool
  | [] => true
  | x::xs => x.2 && below x.1 xs

theorem nonpos_ok (xs : Number) (h : nonpos xs) : value xs ≤ 0 := by
  cases xs with
  | nil => exact le_rfl
  | cons x xs =>
    simp only [nonpos,Bool.and_eq_true] at h
    simp only [value,unit,h.1,if_true]
    linarith only [(le_abs_self _).trans (below_ok _ _ h.2).le]

def le (xs ys : Number) := nonpos (normalize (xs ++ neg ys)).reverse

theorem le_ok {xs ys : Number} (h : le xs ys) : value xs ≤ value ys := by
  have a := nonpos_ok _ h
  simpa only [reverse,normalize_ok,append,neg_ok,← sub_eq_add_neg,sub_nonpos] using a

def eq (xs ys : Number) := (normalize (xs ++ neg ys)).isEmpty

theorem eq_ok {xs ys : Number} (h : eq xs ys) : value xs = value ys := by
  have e : normalize (xs ++ neg ys) = [] := List.isEmpty_iff.mp h
  have a := congrArg value e
  simpa only [value,normalize_ok,append,neg_ok,← sub_eq_add_neg,sub_eq_zero] using a


def bounded (k : ℤ) (xs : Number) :=
  le xs [(k,false)] && le (neg xs) [(k,false)]

theorem bounded_ok {k : ℤ} {xs : Number} (h : bounded k xs) : |value xs| ≤ 2^k := by
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
  have a := le_ok p
  have b := le_ok q
  simp only [value,unit,Bool.false_eq_true,↓reduceIte,add_zero,neg_ok] at a b
  exact abs_le.mpr ⟨by linarith,a⟩

def grid (k : ℤ) (xs : Number) := xs.all fun x => decide (k ≤ x.1)

theorem grid_ok {k : ℤ} {xs : Number} (h : grid k xs) : Ent k (value xs) := by
  induction xs with
  | nil => exact Ent.zero
  | cons x xs ih =>
    simp only [grid,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨d,hd⟩ := ih h.2
    obtain ⟨z,hz⟩ := (Ent.power (e:=x.1)).mono h.1
    rw [value,hd,unit]
    split
    · exact ⟨-z+d,by rw [hz,Int.cast_add,Int.cast_neg];ring⟩
    exact ⟨z+d,by rw [hz,Int.cast_add,mul_add]⟩

def split (q b : ℕ) (source target c g l : Number) :=
  eq source (target ++ c ++ g ++ l) && grid (-(b:ℤ)) c &&
    grid q g && bounded (-(q:ℤ)) l

theorem split_ok {q b : ℕ} {source target c g l : Number}
    (h : split q b source target c g l) :
    Ent (-(b:ℤ)) (value c) ∧
    value source - value target = value c + value g + value l ∧
    Ent q (value g) ∧ |value l| ≤ (2:ℚ)^(-(q:ℤ)) ∧
    Near q (value source - value c) (value target) := by
  simp only [split,Bool.and_eq_true] at h
  obtain ⟨⟨⟨e,cost⟩,high⟩,low⟩ := h
  have a := eq_ok e
  simp only [append] at a
  have u := grid_ok high
  have v := bounded_ok low
  refine ⟨grid_ok cost,by rw [a];ring,u,v,?_⟩
  obtain ⟨z,hz⟩ := u
  rw [zpow_natCast] at hz
  refine ⟨z,?_⟩
  rw [← hz,a]
  convert v using 2
  ring

end AtgCheck.Binary
