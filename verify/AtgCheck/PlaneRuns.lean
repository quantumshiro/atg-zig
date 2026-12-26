import AtgCheck.PlaneNetwork

/-! A certificate needs only the endpoints of the retained intervals.
Omitted bits must vanish. Isolated positions and gaps use the same
rule. Results apply also when the last occupied digit cancels. -/
namespace AtgCheck.Planes
open Finset
variable {h j i k n x : ℕ}

theorem aligned_read {d : ℕ → ℤ} (hd : Regular d) (lt : i < n) :
    signed (value d n) i = lookup d (value d n).sign i := by
  have h := orientation d n
  have p : 0≤value (aligned d (value d n).sign) n := by rw [h]; positivity
  have q := from_signed (hd.aligned _) p i lt
  rw [h,Int.natAbs_natCast] at q
  rw [signed,q]
  rfl

theorem stable {d : ℕ → ℤ} (hd : Regular d) {a b : ℕ} (u : b ≤ n)
    (rule : b = a+1 ∨ ∀ k ∈ Ico a b, d k=0) (e : i ∈ Ico a b) :
    signed (value d n) i = signed (value d n) a := by
  have ⟨l,r⟩ := mem_Ico.mp e
  rcases rule with one|free
  · rw [show i = a by omega]
  rw [aligned_read hd (r.trans_le u),aligned_read hd (by omega)]
  exact constant _ _ free e

variable {K : Type*} [Fintype K]

/-- Retained intervals for one table. The same endpoints are used for
every entry, including zeros. -/
structure Runs (K : Type*) [Fintype K] (n : ℕ) where
  lo : K → ℕ
  hi : K → ℕ
  valid : ∀ j, lo j < hi j ∧ hi j ≤ n
  separate : (↑(univ : Finset K) : Set K).PairwiseDisjoint fun j => Ico (lo j) (hi j)

namespace Runs
variable (r : Runs K n)
def Supports (d : ℕ → ℤ) :=
  Regular d ∧
  (∀ j, r.hi j = r.lo j+1 ∨ ∀ k ∈ Ico (r.lo j) (r.hi j), d k=0) ∧
  ∀ k < n, (∀ j, k ∉ Ico (r.lo j) (r.hi j)) → signed (value d n) k=0

def weight (j : K) : ℤ := 2^(r.hi j) - 2^(r.lo j)

theorem exact_sum {d : ℕ → ℤ} (s : r.Supports d) :
    ∑ j, r.weight j * signed (value d n) (r.lo j) = value d n := by
  let U := univ.biUnion (fun j => Ico (r.lo j) (r.hi j))
  have sub : U ⊆ range n := by
    intro x h
    obtain ⟨j,_,e⟩ := mem_biUnion.mp h
    exact mem_range.mpr ((mem_Ico.mp e).2.trans_le (r.valid j).2)
  have bound : (value d n).natAbs < 2^n := by
    exact_mod_cast (show ((value d n).natAbs:ℤ)<(2:ℤ)^n by
      rw [Int.natCast_natAbs]; exact small s.1 n)
  calc
    _ = ∑ i ∈ U, (2:ℤ)^i*signed (value d n) i := by
      unfold U
      rw [sum_biUnion r.separate]
      refine sum_congr rfl fun j _ => ?_
      exact (run _ _ _ (r.valid j).1.le (fun i e => stable s.1 (r.valid j).2 (s.2.1 j) e)).symm
    _ = ∑ i ∈ range n, (2:ℤ)^i*signed (value d n) i := by
      refine sum_subset sub fun i h z => ?_
      have x := s.2.2 i (mem_range.mp h) fun j e => z (mem_biUnion.mpr ⟨j,mem_univ _,e⟩)
      rw [x,mul_zero]
    _ = _ := restore bound

end Runs
end AtgCheck.Planes
