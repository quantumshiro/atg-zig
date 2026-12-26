import AtgCheck.HistogramNumber

/-! The concrete selector format of histogram.zig. The two reserved
headers are distinct, even if a class contains no terms. -/
namespace AtgCheck.Histogram
variable {n : ℕ} {t : Fin n → Class} {s d : ℕ}

structure Fits (t : Fin n → Class) (s d : ℕ) : Prop where
  start : size t .ordinary + 2 ≤ 2^s
  high : size t .high ≤ 2^d
  low : size t .low ≤ 2^d

def suffix (t : Fin n → Class) (d : ℕ) (i : Fin n) :=
  if t i = .ordinary then [] else fixed d (rank t i)

namespace Fits
variable (p : Fits t s d)
include p

lemma index {i j : Fin n} (eq : fixed s (number t i) = fixed s (number t j)) :
    number t i = number t j :=
  fixed_unique ((top t i).trans_le p.start) ((top t j).trans_le p.start) eq

lemma extra {i : Fin n} (h : t i ≠ .ordinary) : rank t i < 2^d := by
  apply (rank_lt t i).trans_le
  cases he : t i with
  | ordinary => contradiction
  | high => exact p.high
  | low => exact p.low

lemma identifies {i j : Fin n} (eq : fixed s (number t i) = fixed s (number t j))
    (q : suffix t d i = suffix t d j) : i=j := by
  have same := p.index eq
  have cl := class_eq t same
  refine rank_unique t cl ?_
  by_cases h : t i = .ordinary
  · simpa only [number,h,← cl] using same
  have z := mt (cl.trans ·) h
  rw [suffix, suffix, if_neg h, if_neg z] at q
  exact fixed_unique (p.extra h) (p.extra z) q

def code : Code (Fin n) where
  width := s
  tag i := fixed s (number t i)
  extra := suffix t d
  width_ok _ := fixed_len _ _
  positive := by
    have a := p.start
    by_contra! h
    have : s = 0 := by omega
    rw [this,pow_zero] at a
    omega
  size i j h := by
    have q := class_eq t (p.index h)
    simp only [suffix,q]
    split <;> simp
  identifies _ _ e u := p.identifies e u

theorem sequence : Function.Injective p.code.pack := p.code.injective

end Fits
end AtgCheck.Histogram
