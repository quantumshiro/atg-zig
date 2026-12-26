import AtgCheck.ZigPointerSource
import AtgCheck.ZigChoose

/-! Exact typed syntax for increasing combinations in lexicographic
order. The suffix update adds the distance j-i to the pivot. -/
namespace AtgCheck.Zig
namespace Kernels

abbrev Subset : Ctx := [("n",.word),("i",.word),("out",.buffer)]
abbrev SubsetIter : Ctx := ("k",.word)::("x",.word)::("j",.word)::Subset

def searchInc : Cmd .void SubsetIter := .update r1 .add (.lit 1) .done

def searchIter : Cmd .void SubsetIter :=
  .decl "size" false false
    (.binomial (.bin .sub (.bin .sub x3 x1) (.lit 1))
      (.bin .sub (.bin .sub (.capacity x5) x0) (.lit 1))) <|
  .guard (.cmp .lt x3 x0) .leave <|
  .update r3 .sub x0 .done

def cursor : Pointer.Cursor .void SubsetIter :=
  .search (.boolean true) searchInc searchIter x1 searchInc

def subset : Pointer.Program Subset .void := ⟨"subset",true,
  .guard (.cmp .ge x1 (.binomial x0 (.capacity x2))) (.err .invalidIndex) <|
  .localWord "j" false x1 <|
  .localWord "x" true (.lit 0) <|
  .pointers r4 none "v" "k" cursor (.plain .done)⟩

abbrev Rank : Ctx := [("n",.word),("xs",.view)]
abbrev RankIter : Ctx :=
  ("x",.word)::("k",.word)::("rank",.word)::("lo",.word)::Rank

def rankIter : Cmd .word RankIter :=
  .guard (.or (.cmp .lt x0 x3) (.cmp .ge x0 x4)) (.err .invalidIndex) <|
  .decl "left" false false (.bin .sub (.len x5) x1) <|
  .assign r3 (.checked .add x3 (.bin .sub
    (.binomial (.bin .sub x5 x4) x0) (.binomial (.bin .sub x5 x1) x0))) <|
  .assign r4 (.bin .add x1 (.lit 1)) .done

def subsetIndex : Fn Rank .word := ⟨"subsetIndex",true,.inferred,
  .guard (.cmp .gt (.len x1) x0) (.err .invalidIndex) <|
  .decl (t := .word) "lo" true true (.lit 0) <|
  .decl (t := .word) "rank" true true (.lit 0) <|
  .indexed x3 "x" "k" rankIter (.ret x0)⟩

abbrev Next : Ctx := [("n",.word),("xs",.buffer)]
abbrev NextIter : Ctx := ("i",.word)::Next

def fillNext : Pointer.Cursor .boolean (("j",.word)::NextIter) :=
  .put (.bin .add (.slot x3 x1) (.parens (.bin .sub x0 x1)))

def nextIter : Pointer.Stmt .boolean NextIter :=
  .update r0 .sub (.lit 1) <|
  .guard (.cmp .eq (.slot x2 x0) (.bin .add (.bin .sub x1 (.capacity x2)) x0)) .again <|
  .setOp r2 x0 .add (.lit 1) <|
  .pointers r2 (some (.bin .add x0 (.lit 1))) "v" "j" fillNext (.plain (.ret (.boolean true)))

def nextSubset : Pointer.Program Next .boolean := ⟨"nextSubset",false,
  .localWord "i" false (.capacity x1) <|
  .loop (.cmp .gt x0 (.lit 0)) nextIter (.plain (.ret (.boolean false)))⟩

end Kernels
end AtgCheck.Zig
