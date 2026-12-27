import AtgCheck.IslandRamTagged

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! Padding instructions and initial data to the public maxima
preserves every trace value, even a rejection. -/
namespace Link
variable {b steps : ℕ} (u : Link b steps)

def extend (n m : ℕ) : Link b steps where
  code := u.code ++ List.replicate (n-u.code.length) .reject
  size := max u.size m
  data := u.data
  zero i h := u.zero i ((le_max_left _ _).trans h)

theorem padded {n m : ℕ} (i : u.code.length ≤ n) (j : u.size ≤ m) :
    (u.extend n m).code.length = n ∧ (u.extend n m).size = m := by
  simp [extend,max_eq_right j,Nat.add_sub_of_le i]

theorem same (n m : ℕ) (r : Slots b steps) : (u.extend n m).value r = u.value r := by
  simp only [value,extend,appended]
  generalize n-u.code.length = i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.replicate_succ',←List.append_assoc,appended,ih]

end Link

namespace Collection
variable {b steps k n : ℕ} {f : Collection n} {p : f.Ports k}
  {x : Fin k → Bool} {s : Shape b steps} (hb : 0<b)
  {c m : ℕ} (h : s.Fits ((f.link hb p steps x).extend c m))
  (small : f.space k b ≤ 2^b) (time : f.cost hb p < steps)

include small time in
theorem padded :
    (∑ g, h.score g) = (f.feed p x).signed ∧
    (∑ g, |h.score g|) = (f.feed p x).count := by
  rw [h.evaluate,h.absolute]
  simp only [Link.same,raw]
  exact f.uniform hb p small time x

include small time in
theorem padded_exact (coherent : Region.Agrees p x) :
    (∑ g, h.score g) = f.signed ∧ (∑ g, |h.score g|) = f.count := by
  rw [h.evaluate,h.absolute]
  simp only [Link.same,raw]
  exact contraction hb small coherent time

end Collection
end AtgCheck.IslandRam
