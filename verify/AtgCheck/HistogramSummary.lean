import AtgCheck.HistogramSix
import AtgCheck.ShrinkGlobal

/-! From an ordered list of fine types to a public occurrence report.
Selectors are present on every supply edge, including corrections. -/
namespace AtgCheck.Histogram
open Finset
variable {K : Type} [Fintype K] [DecidableEq K]

structure Summary where
  high : ℕ
  low : ℕ
  shift : ℤ
  selector : ℕ
  supply : Fin 8 → ℕ
  first : ℕ
  second : ℕ

def half (x : Fin 8 → ℕ) (off : Bool) (i : Fin 4) :=
  x ⟨if off then 4+i.val else i.val, by split <;> omega⟩

def summary (c : Catalog K (Fin 8)) (m : K → ℕ) : Summary :=
  let w := fun e => sum (c.field e) m
  ⟨sum c.high m, sum c.low m, sum c.exponent m, sum c.selector m,
   w, Shrink.raw (half w true), Shrink.raw (half w false)⟩

variable {n : ℕ} (c : Catalog K (Fin 8)) (x : Fin n → K)

theorem literal :
    let w := fun e => ∑ i, c.field e (x i)
    summary c (counts x) =
      ⟨∑ i, c.high (x i), ∑ i, c.low (x i), ∑ i, c.exponent (x i),
        ∑ i, c.selector (x i), w, Shrink.raw (half w true), Shrink.raw (half w false)⟩ := by
  simp only [summary,recover]

theorem correction_bound :
    (summary c (counts x)).high + (summary c (counts x)).low ≤ n*c.scale := by
  simpa only [Fintype.card_fin,summary] using c.total x

theorem same (y : Fin n → K) (h : counts x = counts y) :
    summary c (counts x) = summary c (counts y) := congrArg (summary c) h

variable {J : Type} [Fintype J] (R : J → Summary)

/-- The budget is applied separately to high and low over the union.
The squared charge uses their sum at each occurrence. -/
theorem charge :
    ∑ i, ((R i).high + (R i).low)^2 ≤
      ((∑ i, (R i).high) + (∑ i, (R i).low))^2 := by
  rw [←sum_add_distrib]
  let f := fun i => (R i).high + (R i).low
  change ∑ i, (f i)^2 ≤ (∑ i, f i)^2
  rw [sq, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sq]
  exact Nat.mul_le_mul_left _ (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_univ i))

end AtgCheck.Histogram
