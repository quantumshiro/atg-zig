import AtgCheck.ZigCheckSet

/-! Chained source calls to checkSet and contains. The caller
accepts exactly permutations of the complete finite index range. -/
namespace AtgCheck.Zig
open Kernels

namespace CheckSet

def link (p fuel : ℕ) (f : Imports) : Imports :=
  { Contains.link p fuel f with checkSet := fun n xs =>
      (checkSet.run p fuel (Contains.link p fuel f) (n,xs,())).2 }

theorem call (p fuel : ℕ) (f : Imports) (n : ℕ) (xs : List ℕ) :
    (link p fuel f).checkSet n xs = test n xs :=
  congrArg Prod.snd (execute p fuel f n xs)

end CheckSet

namespace Permutation

def test (n : ℕ) (xs : List ℕ) : Result Unit :=
  if xs.length = n then CheckSet.test n xs else .error (.err .invalidShape)

theorem execute (p fuel : ℕ) (f : Imports) (n : ℕ) (xs : List ℕ) :
    permutation.run p fuel (CheckSet.link p fuel f) (n,xs,()) = ((n,xs,()),test n xs) := by
  by_cases h : xs.length = n
  · simp [permutation,Fn.run,Cmd.exec,Expr.eval,Ref.read,ok_bind,Cmp.eval,h,test,CheckSet.call]
    cases CheckSet.test n xs <;> exact ⟨rfl,rfl⟩
  simp [permutation,Fn.run,Cmd.exec,Expr.eval,Ref.read,ok_bind,Cmp.eval,h,test,Run.bind,finish]

theorem success (n : ℕ) (xs : List ℕ) :
    test n xs = .ok () ↔ xs.Perm (List.range n) := by
  by_cases h : xs.length = n
  · rw [test,if_pos h,CheckSet.success]
    constructor
    · rintro ⟨d,b⟩
      have s : xs ⊆ List.range n := fun i m => List.mem_range.mpr (b i m)
      exact (d.subperm s).perm_of_length_le (by simp [h])
    intro e
    exact ⟨e.nodup_iff.mpr List.nodup_range,fun _ m => List.mem_range.mp (e.subset m)⟩
  rw [test,if_neg h]
  exact ⟨fun e => (nomatch e),fun e => (h (by simpa using e.length_eq)).elim⟩

def Correct (fnc : Fn Permutation .void) : Prop :=
  ∀ p fuel f (n : ℕ) (xs : List ℕ),
    let out := fnc.run p fuel (CheckSet.link p fuel f) (n,xs,())
    out = ((n,xs,()),test n xs) ∧ (out.2 = .ok () ↔ xs.Perm (List.range n))

theorem correct : Correct permutation := by
  intro p fuel f n xs
  rw [execute]
  exact ⟨rfl,success n xs⟩

end Permutation
end AtgCheck.Zig
