import AtgCheck.Binary
import Mathlib.Data.Nat.Bits

/-! Move gate coefficients to the signed-digit checker without expanding
the power of two carried by a descriptor. -/
namespace AtgCheck.Binary
open OAI.NumberTheory.HeckeWeil.Flats

def digits : List Bool → Number
  | [] => []
  | b::bs => (if b then [(0,false)] else []) ++ shift 1 (digits bs)

lemma digits_ok (n : ℕ) : value (digits n.bits) = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [digits,value]
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h,digits,append,shift_ok,ih,Nat.bit_val]
    cases b <;> simp [value,unit] <;> ring

def integer (m : ℤ) : Number :=
  if m < 0 then neg (digits m.natAbs.bits) else digits m.natAbs.bits

@[simp] theorem integer_ok (m : ℤ) : value (integer m) = m := by
  unfold integer
  split <;> simp only [neg_ok,digits_ok] <;> rw [← Int.cast_natCast (R:=ℚ) m.natAbs,Int.natCast_natAbs]
  · rw [abs_of_neg (by assumption),Int.cast_neg,neg_neg]
  · rw [abs_of_nonneg (by omega)]

def terms : List (ℤ × ℤ) → Number
  | [] => []
  | (m,k)::xs => shift k (integer m) ++ terms xs

def evaluate (xs : List (ℤ × ℤ)) := (xs.map fun x => (x.1:ℚ)*2^x.2).sum

theorem terms_ok (xs : List (ℤ × ℤ)) : value (terms xs) = evaluate xs := by
  induction xs with
  | nil => simp [terms,value,evaluate]
  | cons x xs ih =>
    rcases x with ⟨m,k⟩
    rw [terms,append,shift_ok,integer_ok,ih]
    simp [evaluate]

def mask (x k v : ℕ) (c : Number) : Number :=
  if x &&& k = v then c else []

lemma mask_ok (x k v : ℕ) (c : Number) :
    value (mask x k v c) = if x &&& k = v then value c else 0 := by
  unfold mask
  split <;> simp [value]

theorem near_terms {q b : ℕ} {source target : List (ℤ × ℤ)} {c g l : Number}
    (h : split q b (terms source) (terms target) c g l) :
    Near q (evaluate source - value c) (evaluate target) := by
  rw [← terms_ok, ← terms_ok]
  exact (split_ok h).2.2.2.2


def recovery (n b : ℕ) (i z f c g l : Number) :=
  eq z (i ++ f) && split (18*n) b i [] c g l && grid (20*n:ℕ) g

theorem recovery_ok {n b : ℕ} {i z f c g l : Number} (h : recovery n b i z f c g l) :
    value z = value i + value f ∧ value i = value c + value g + value l ∧
    Ent (-(b:ℤ)) (value c) ∧ Ent (20*n:ℕ) (value g) ∧
    |value l| ≤ (2:ℚ)^(-((18*n:ℕ):ℤ)) := by
  simp only [recovery,Bool.and_eq_true] at h
  obtain ⟨⟨a,d⟩,m⟩ := h
  obtain ⟨e,q,_,s,_⟩ := split_ok d
  rw [value,sub_zero] at q
  exact ⟨(eq_ok a).trans (append _ _),q,e,grid_ok m,s⟩

end AtgCheck.Binary
