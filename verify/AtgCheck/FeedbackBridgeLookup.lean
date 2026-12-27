import AtgCheck.FeedbackBridgeSize

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology


namespace Bridge
open StageDescent.Series

/-! A finite fallback using four scratch bits. Its size is
exponential in the number of pins. Faster gate lists can replace
it without changing any theorem about the signed execution. -/
namespace Lookup
variable {k : ℕ} (f : Word k → ℤ)

def test (w : Word k) (i : Fin k) : List (Step k) :=
  [(3,.pin i)] ++ (if w i then [] else [(3,.neg 3)]) ++ [(2,.meet 2 3)]

def check (w : Word k) : List (Step k) :=
  (2,.fixed true) :: (List.finRange k).flatMap (test w)

def collect (z : ℤ) : List (Step k) :=
  (0,.join 0 2) :: (if z < 0 then [(1,.join 1 2)] else [])

def row (w : Word k) : List (Step k) :=
  if f w=0 then [] else check w ++ collect (f w)

def table : Circuit k :=
  ⟨(univ.toList : List (Word k)).flatMap (row f),0,1⟩

variable (x w : Word k) (r : Bits)
open Gate

theorem tested (i : Fin k) :
    after x r (test w i) 0 = r 0 ∧ after x r (test w i) 1 = r 1 ∧
      (after x r (test w i) 2 = true ↔ r 2 = true ∧ x i = w i) := by
  cases e : w i <;> simp [test,e,after,next,eval,Function.update]

lemma append (u v : List (Step k)) : after x r (u++v) = after x (after x r u) v :=
  List.foldl_append

theorem tested_all (l : List (Fin k)) :
    after x r (l.flatMap (test w)) 0 = r 0 ∧ after x r (l.flatMap (test w)) 1 = r 1 ∧
      (after x r (l.flatMap (test w)) 2 = true ↔ r 2 = true ∧ ∀ i ∈ l, x i = w i) := by
  induction l generalizing r with
  | nil => simp [after]
  | cons i l ih =>
    obtain ⟨a,b,c⟩ := tested x w r i
    rw [List.flatMap_cons,append]
    obtain ⟨a',b',c'⟩ := ih (after x r (test w i))
    simp only [a',b',c',a,b,c,List.forall_mem_cons,and_assoc,true_and]

theorem checked :
    after x r (check w) 0 = r 0 ∧ after x r (check w) 1 = r 1 ∧
      (after x r (check w) 2 = true ↔ x=w) := by
  let y := next x r (2,.fixed true)
  have e := tested_all x w y (List.finRange k)
  change after x y _ 0 = _ ∧ after x y _ 1 = _ ∧ (after x y _ 2 = true ↔ _)
  simpa [y,next,eval,funext_iff] using e

lemma collected (z : ℤ) :
    (after x r (collect z) 0 = true ↔ r 0 = true ∨ r 2 = true) ∧
    (after x r (collect z) 1 = true ↔ r 1 = true ∨ r 2 = true ∧ z < 0) := by
  by_cases h : z < 0 <;> simp [collect,h,after,next,eval,Function.update]

theorem one :
    (after x r (row f w) 0 = true ↔ r 0 = true ∨ x=w ∧ f x ≠ 0) ∧
    (after x r (row f w) 1 = true ↔ r 1 = true ∨ x=w ∧ f x < 0) := by
  rw [row]
  split
  next h =>
    by_cases e : x=w
    · simp [after,e,h]
    simp [after,e]
  next h =>
    rw [append]
    obtain ⟨p,n⟩ := collected x (after x r (check w)) (f w)
    obtain ⟨a,b,c⟩ := checked x w r
    simp only [p,n,a,b,c]
    by_cases e : x=w <;> simp [e,h]

theorem all (l : List (Word k)) :
    (after x r (l.flatMap (row f)) 0 = true ↔ r 0 = true ∨ x ∈ l ∧ f x ≠ 0) ∧
    (after x r (l.flatMap (row f)) 1 = true ↔ r 1 = true ∨ x ∈ l ∧ f x < 0) := by
  induction l generalizing r with
  | nil => simp [after]
  | cons v l ih =>
    rw [List.flatMap_cons,append]
    obtain ⟨a,b⟩ := one f x v r
    obtain ⟨p,n⟩ := ih (after x r (row f v))
    simp only [p,n,a,b,List.mem_cons,or_and_right,or_assoc,iff_self,and_self]

theorem works (h : ∀ x, |f x| ≤ 1) : (table f).answer x = f x := by
  obtain ⟨p,n⟩ := all f x (fun _ => false) univ.toList
  simp only [mem_toList,mem_univ,true_and,Bool.false_eq_true,false_or] at p n
  simp only [Circuit.answer,Circuit.result,table,sign,p,n]
  have := abs_le.mp (h x)
  split_ifs <;> omega

end Lookup

end Bridge
end AtgCheck.Feedback
