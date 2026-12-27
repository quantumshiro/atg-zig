import AtgCheck.FeedbackBridgeLookup

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology


namespace Bridge
open StageDescent.Series

namespace Lookup
variable {k : ℕ} (f : Word k → ℤ)

theorem flat {A B : Type} {g : A → List B} {n : ℕ} (h : ∀ a, (g a).length ≤ n)
    (l : List A) : (l.flatMap g).length ≤ n*l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    exact (Nat.add_le_add (h x) ih).trans_eq (add_comm ..)

lemma size (w : Word k) : (row f w).length ≤ 3*k + 3 := by
  have step (i : Fin k) : (test w i).length ≤ 3 := by
    cases h : w i <;> simp [test,h]
  have tail := flat step (List.finRange k)
  rw [List.length_finRange] at tail
  have last : (collect (k:=k) (f w)).length ≤ 2 := by
    by_cases h : f w < 0 <;> simp [collect,h]
  rw [row]
  split
  · exact Nat.zero_le _
  rw [check,List.length_append,List.length_cons]
  omega

theorem gates : (table f).gates.length ≤ (3*k + 3)*2^k := by
  simpa only [table,length_toList,card_univ,words] using flat (size f) univ.toList

theorem registers : (table f).top ≤ 3 := by
  unfold Circuit.top table
  refine max_le (by simp) (Finset.sup_le (fun g hg => ?_))
  obtain ⟨w,_,hw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hg)
  rw [row] at hw
  split at hw
  · contradiction
  rw [List.mem_append] at hw
  rcases hw with h|h
  · rw [check,List.mem_cons] at h
    rcases h with rfl|h
    · simp [Gate.top]
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    cases e : w i <;> simp [test,e] at hi
    · rcases hi with rfl|rfl|rfl <;> simp [Gate.top]
    rcases hi with rfl|rfl <;> simp [Gate.top]
  by_cases e : f w < 0
  · simp [collect,e] at h
    rcases h with rfl|rfl <;> simp [Gate.top]
  simp [collect,e] at h
  subst g
  simp [Gate.top]

end Lookup

namespace Board
variable {F : Type} {frame : Bundle F} {s : Size} {d t : ℕ} (u : Board frame s d t)

def exponential := (3*u.pins + 3)*2^u.pins

structure Room : Prop where
  code : 4*u.exponential + 8 ≤ u.commands
  time : 4*u.exponential + 7 ≤ u.steps
  rom : u.commands < 2^u.width
  regs : u.addr 3 < 2^u.width

theorem lookup (h : u.Room) (f : Word u.pins → ℤ) : u.Capacity (Lookup.table f) := by
  have size : (Lookup.table f).gates.length ≤ u.exponential := Lookup.gates f
  refine Space.capacity ⟨?_,?_,h.rom,?_⟩
  · exact (Nat.add_le_add_right (Nat.mul_le_mul_left 4 size) _).trans h.code
  · exact (Nat.add_le_add_right (Nat.mul_le_mul_left 4 size) _).trans h.time
  exact (Nat.add_le_add_left (Lookup.registers f) _).trans_lt h.regs

end Board

end Bridge
end AtgCheck.Feedback
