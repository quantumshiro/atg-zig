import AtgCheck.GroupTrees

/-! Counts of the zero-width arcs used to complete each degree. At a
positive deficit k we allocate two fresh vertices. Row and column zero
refer to the old vertex. -/
namespace AtgCheck.Repack.Stripe
open Finset

def padding (d k : ℕ) : Fin 3 → Fin 3 → ℕ :=
  ![![0,k,0],![0,0,d],![k,d-k,0]]

def quota (d k : ℕ) (i : Fin 3) := if i=0 then k else d

theorem regular {d k : ℕ} (h : k≤d) (i : Fin 3) :
    padding d k i i = 0 ∧ (∑ j, padding d k i j) = quota d k i ∧
      (∑ j, padding d k j i) = quota d k i := by
  fin_cases i <;> simp [Fin.sum_univ_succ,padding,quota] <;> omega

theorem filled {d u : ℕ} (h : u≤d) (i : Fin 3) :
    let old := if i=0 then u else 0
    old+(∑ j, padding d (d-u) i j) = d ∧
      old+(∑ j, padding d (d-u) j i) = d := by
  have e := regular (Nat.sub_le d u) i
  dsimp only
  rw [e.2.1,e.2.2,quota]
  split <;> omega

theorem reverse {u v d : ℕ} (h : u+v ≤ d) :
    u+v+(d-(u+v))=d ∧ v+u+(d-(u+v))=d := by omega

end AtgCheck.Repack.Stripe
