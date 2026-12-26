import AtgCheck.PlaneRuns

/-! Run weights in the ambient dyadic field and mixed-radix gate
selection. An arbitrary common offset handles fractional entries. -/
namespace AtgCheck.Planes
open Finset
variable {h j i k n x : ℕ}

def multiplier (offset : ℤ) (lo hi : ℕ) :=
  (2:ℚ)^(offset+hi) - (2:ℚ)^(offset+lo)

theorem factor (offset : ℤ) (lo hi : ℕ) : multiplier offset lo hi =
    (2:ℚ)^offset * ((2:ℤ)^hi - 2^lo : ℤ) := by
  simp [multiplier,zpow_add₀ (show (2:ℚ)≠0 by norm_num),mul_sub]

theorem Runs.dyadic {K : Type*} [Fintype K] (r : Runs K n)
    {d : ℕ → ℤ} (s : r.Supports d) (offset : ℤ) :
    ∑ j, multiplier offset (r.lo j) (r.hi j) * (signed (value d n) (r.lo j) : ℚ) =
      (2:ℚ)^offset * (value d n:ℚ) := by
  have e : ∑ j, (r.weight j:ℚ) * (signed (value d n) (r.lo j) : ℚ) =
      (value d n : ℚ) := by exact_mod_cast r.exact_sum s
  rw [← e,mul_sum]
  exact sum_congr rfl fun j _ => by rw [factor,mul_assoc]; rfl

theorem grouped {I P : Type*} [Fintype I] [Fintype P] [DecidableEq I]
    {K : I → Type*} [∀ i, Fintype (K i)] {n : I → ℕ}
    (r : ∀ i, Runs (K i) (n i)) (offset : I → ℤ) (w : P → ℚ)
    (d : I → P → ℕ → ℤ) (s : ∀ i p, (r i).Supports (d i p)) :
    ∑ p, w p * ∏ i, ((2:ℚ)^(offset i) * (value (d i p) (n i):ℚ)) =
      ∑ k : (i : I) → K i, (∏ i, multiplier (offset i) ((r i).lo (k i)) ((r i).hi (k i))) *
        (∑ p, w p * ∏ i, (signed (value (d i p) (n i)) ((r i).lo (k i)):ℚ)) := by
  exact expand (K:=K) w (fun i p => (2:ℚ)^(offset i) * (value (d i p) (n i):ℚ))
    (fun i j => multiplier (offset i) ((r i).lo j) ((r i).hi j))
    (fun i j p => (signed (value (d i p) (n i)) ((r i).lo j):ℚ))
    (fun i p => (r i).dyadic (s i p) (offset i))

end AtgCheck.Planes
