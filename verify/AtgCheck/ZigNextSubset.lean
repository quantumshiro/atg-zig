import AtgCheck.ZigNextLoop

/-! Every increasing combination advances to its immediate
lexicographic successor, or remains unchanged at the last one.
There is no bound on the number of combinations. Only n must fit. -/
namespace AtgCheck.Zig
open Kernels
open Combinations

namespace NextSubset
variable {p n fuel : ℕ}

def lowered : Fn Next .boolean := ⟨"nextSubset",true,.none,
  .decl (t := .word) "i" true false (.capacity x1) <|
  .loop (.cmp .gt x0 (.lit 0)) .done nextBody (.ret (.boolean false))⟩

theorem source : nextSubset.run = lowered.run := nextSubset.compiled rfl

theorem execute (hp : 0 < p) (hn : Fits p n) (f : Imports)
    (xs : List ℕ) (g : Good n 0 xs) (budget : xs.length ≤ fuel) :
    Report n xs (nextSubset.run p fuel f (n,packed xs,())) := by
  have emp : last n 0 = [] := rfl
  have e := loop hp hn fuel f xs 0 fuel (by simpa only [emp,List.append_nil]) budget
  rw [source]
  simpa only [lowered,Fn.run,Cmd.exec,Expr.eval,Ref.read,ok_bind,check_zero,
    pure_ok,Cmp.eval,gt_iff_lt,packed_length,Run.enter,Run.pop,Run.expect_ok,emp,List.append_nil,
    commit] using! e

def Correct (fnc : Pointer.Program Next .boolean) : Prop :=
  ∀ p fuel f (n : ℕ) (xs : List ℕ), 0 < p → Fits p n → Good n 0 xs → xs.length ≤ fuel →
    Report n xs (fnc.run p fuel f (n,packed xs,()))

theorem correct : Correct nextSubset := by
  intro p fuel f n xs hp hn g budget
  exact execute hp hn f xs g budget

def Successor (fnc : Pointer.Program Next .boolean) : Prop :=
  ∀ p fuel f (n k i : ℕ), 0 < p → Fits p n → i < n.choose k → k ≤ fuel →
    let xs := unrank 0 n k i
    let out := fnc.run p fuel f (n,packed xs,())
    out = if i+1 < n.choose k then
        ((n,packed (unrank 0 n k (i+1)),()),.ok true)
      else ((n,packed xs,()),.ok false)

theorem successor : Successor nextSubset := by
  intro p fuel f n k i hp hn hi budget xs out
  have g : Good n 0 xs ∧ xs.length = k ∧ rank n 0 xs = i := by
    simpa only [Nat.zero_add] using unrank_valid 0 n k i hi
  have h : Report n xs out := execute hp hn f xs g.1 (by rw [g.2.1]; exact budget)
  rcases h with ⟨lastEq,e⟩ | ⟨ys,gy,len,idx,e⟩
  · rw [g.2.2,g.2.1] at lastEq
    rw [if_neg (by omega)]
    exact e
  rw [g.2.1] at len
  rw [g.2.2] at idx
  have hlt := gy.rank_bound
  rw [Nat.sub_zero,len,idx] at hlt
  rw [if_pos hlt]
  have u : Good n 0 (unrank 0 n k (i+1)) ∧ (unrank 0 n k (i+1)).length = k ∧
      rank n 0 (unrank 0 n k (i+1)) = i+1 := by
    simpa only [Nat.zero_add] using unrank_valid 0 n k (i+1) hlt
  have eq := unique gy u.1 (len.trans u.2.1.symm) (idx.trans u.2.2.symm)
  exact eq ▸ e

end NextSubset
end AtgCheck.Zig
