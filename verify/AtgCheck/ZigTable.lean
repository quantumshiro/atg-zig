import AtgCheck.ZigSizeStep
import Mathlib.Data.List.Range
import Mathlib.Logic.Function.Basic

/-! Representation of a fully initialized output slice. -/
namespace AtgCheck.Zig

def table {α : Type} (n : ℕ) (f : ℕ → α) : Buffer α :=
  (List.range n).map (fun i => some (f i))

namespace table
variable {α : Type} {n i : ℕ} {f g : ℕ → α}

@[simp] theorem length (n : ℕ) (f : ℕ → α) : (table n f).length = n := by
  simp [table]

@[simp] theorem constant (n : ℕ) (x : α) :
    table n (fun _ => x) = List.replicate n (some x) := by
  simp [table,List.map_const']

theorem slot (h : i < n) (f : ℕ → α) : (table n f)[i]? = some (some (f i)) := by
  simp [table,List.getElem?_range h]

theorem read (h : i < n) (f : ℕ → α) : load (table n f) i = .ok (f i) := by
  simp [load,get,slot h,ok_bind]

theorem congr (h : ∀ i < n, f i = g i) : table n f = table n g := by
  apply List.map_congr_left
  intro i m
  exact congrArg some (h i (List.mem_range.mp m))

theorem set (h : i < n) (f : ℕ → α) (x : α) :
    (table n f).set i (some x) = table n (Function.update f i x) := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < n
  · by_cases e : i = j
    · subst j
      rw [List.getElem?_set,if_pos rfl,length,if_pos h,slot h,Function.update_self]
    rw [List.getElem?_set,if_neg e,slot hj,slot hj,Function.update_of_ne (Ne.symm e)]
  rw [List.getElem?_eq_none (by simp [le_of_not_gt hj]),List.getElem?_eq_none (by simp [le_of_not_gt hj])]

theorem put (h : i < n) (f : ℕ → α) (x : α) :
    write (table n f) i x = .ok (table n (Function.update f i x)) := by
  rw [write,if_pos (by simpa using h),set h]

theorem initialized (n : ℕ) (f : ℕ → α) : none ∉ table n f := by simp [table]

end table
end AtgCheck.Zig
