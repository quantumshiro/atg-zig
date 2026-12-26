import AtgCheck.ZigSource

/-! Typed syntax of finite kernels. References are numbered from
the front of the current stack. The displayed variable names are
recovered from that same stack by the syntax projection. -/
namespace AtgCheck.Zig
scoped notation "r0" => Ref.here
scoped notation "r1" => Ref.next (Ref.here)
scoped notation "r2" => Ref.next (Ref.next (Ref.here))
scoped notation "r3" => Ref.next (Ref.next (Ref.next (Ref.here)))
scoped notation "r4" => Ref.next (Ref.next (Ref.next (Ref.next (Ref.here))))
scoped notation "r5" => Ref.next (Ref.next (Ref.next (Ref.next (Ref.next (Ref.here)))))
scoped notation "r6" => Ref.next (Ref.next (Ref.next (Ref.next (Ref.next (Ref.next (Ref.here))))))
scoped notation "r7" => Ref.next (Ref.next (Ref.next (Ref.next (Ref.next (Ref.next (Ref.next (Ref.here)))))))

scoped notation "x0" => Expr.var r0
scoped notation "x1" => Expr.var r1
scoped notation "x2" => Expr.var r2
scoped notation "x3" => Expr.var r3
scoped notation "x4" => Expr.var r4
scoped notation "x5" => Expr.var r5
scoped notation "x6" => Expr.var r6
scoped notation "x7" => Expr.var r7

namespace Kernels

abbrev Size : Ctx := [("dims",.view)]
abbrev SizeIter : Ctx := ("d",.word)::("n",.word)::Size

def sizeIter : Cmd .word SizeIter :=
  .guard (.cmp .eq x0 (.lit 0)) (.err .invalidDimension) <|
  .assign r1 (.checked .mul x1 x0) .done

def size : Fn Size .word := ⟨"size",true,.inferred,
  .decl (t := .word) "n" true true (.lit 1) <|
  .each x1 "d" sizeIter (.ret x0)⟩

abbrev Encode : Ctx := [("dims",.view),("coords",.view)]
abbrev EncodeIter : Ctx := ("d",.word)::("i",.word)::("index",.word)::Encode

def encodeIter : Cmd .word EncodeIter :=
  .guard (.cmp .ge x1 x0) (.err .invalidIndex) <|
  .assign r2 (.checked .add (.checked .mul x2 x0) x1) .done

def encode : Fn Encode .word := ⟨"encode",true,.inferred,
  .guard (.cmp .ne (.len x0) (.len x1)) (.err .invalidShape) <|
  .decl (t := .word) "index" true true (.lit 0) <|
  .zip x1 x2 "d" "i" encodeIter (.ret x0)⟩

abbrev Decode : Ctx := [("dims",.view),("index",.word),("coords",.buffer)]
abbrev DecodeIter : Ctx := ("x",.word)::("i",.word)::Decode

def decodeIter : Cmd .void DecodeIter :=
  .update r1 .sub (.lit 1) <|
  .guard (.cmp .eq (.index x2 x1) (.lit 0)) (.err .invalidDimension) <|
  .put r4 x1 (.bin .mod x0 (.index x2 x1)) <|
  .update r0 .div (.index x2 x1) .done

def decode : Fn Decode .void := ⟨"decode",true,.inferred,
  .guard (.cmp .ne (.len x0) (.capacity x2)) (.err .invalidShape) <|
  .decl "i" true false (.len x0) <|
  .decl "x" true false x2 <|
  .loop (.cmp .gt x1 (.lit 0)) .done decodeIter <|
  .guard (.cmp .ne x0 (.lit 0)) (.err .invalidIndex) .done⟩

abbrev Contains : Ctx := [("indices",.view),("x",.word)]
def contains : Fn Contains .boolean := ⟨"contains",true,.none,
  .ret (.indexFound x0 x1)⟩

abbrev CheckSet : Ctx := [("limit",.word),("indices",.view)]
abbrev CheckIter : Ctx := ("i",.word)::("j",.word)::CheckSet

def checkIter : Cmd .void CheckIter :=
  .guard (.cmp .ge x0 x2) (.err .invalidIndex) <|
  .guard (.contains (.slice x3 (.lit 0) x1) x0) (.err .duplicateIndex) .done

def checkSet : Fn CheckSet .void := ⟨"checkSet",true,.inferred,
  .indexed x1 "i" "j" checkIter .done⟩

abbrev Permutation : Ctx := [("n",.word),("order",.view)]
def permutation : Fn Permutation .void := ⟨"permutation",true,.inferred,
  .guard (.cmp .ne (.len x1) x0) (.err .invalidShape) <|
  .invoke (.checkSet x0 x1) .done⟩

abbrev Mask : Ctx := [("allocator",.allocator),("n",.word),("indices",.view)]
abbrev MaskIter : Ctx := ("i",.word)::("out",.flags)::Mask

def maskIter : Cmd .flags MaskIter :=
  .guard (.cmp .ge x0 x3) (.err .invalidIndex) <|
  .guard (.flag x1 x0) (.err .duplicateIndex) <|
  .mark r1 x0 (.boolean true) .done

def mask : Fn Mask .flags := ⟨"mask",true,.inferred,
  .allocFlags r0 x1 "out" (.boolean false) <|
  .each x3 "i" maskIter (.ret x0)⟩

abbrev Group : Ctx := [("a",.allocator),("dims",.view),("groups",.view),("count",.word)]
abbrev GroupIter : Ctx := ("d",.word)::("g",.word)::("out",.buffer)::Group

def groupIter : Cmd .buffer GroupIter :=
  .guard (.cmp .ge x1 x6) (.err .invalidIndex) <|
  .guard (.cmp .eq x0 (.lit 0)) (.err .invalidDimension) <|
  .put r2 x1 (.checked .mul (.slot x2 x1) x0) .done

def groupedShape : Fn Group .buffer := ⟨"groupedShape",true,.inferred,
  .guard (.cmp .ne (.len x1) (.len x2)) (.err .invalidShape) <|
  .allocWords r0 x3 "out" (.lit 1) <|
  .zip x2 x3 "d" "g" groupIter (.ret x0)⟩

abbrev Sign : Ctx := [("first",.view),("second",.view)]
abbrev SignIter : Ctx := ("k",.word)::("l",.word)::("prev",.u .w1)::("odd",.u .w1)::Sign

def signIter : Cmd (.i .w8) SignIter :=
  .update r3 .bitXor (.bin .bitAnd x2 (.asType (.trunc x0))) <|
  .update r2 .bitXor (.trunc x1) .done

def splitSign : Fn Sign (.i .w8) := ⟨"splitSign",true,.inferred,
  .guard (.cmp .ne (.len x0) (.len x1)) (.err .invalidShape) <|
  .decl (t := .u .w1) "odd" true true (.lit 0) <|
  .decl (t := .u .w1) "prev" true true (.lit 0) <|
  .zip x2 x3 "k" "l" signIter <|
  .ret (.ite (.cmp .eq x1 (.lit 0)) (.int 1) (.neg (.int 1)))⟩

abbrev Gcd : Ctx := [("a0",.u .w256),("b0",.u .w256)]
abbrev GcdIter : Ctx := ("b",.u .w256)::("a",.u .w256)::Gcd

def gcdIter : Cmd (.u .w256) GcdIter :=
  .decl "r" false false (.bin .mod x1 x0) <|
  .assign r2 x1 <|
  .assign r1 x0 .done

def gcd : Fn Gcd (.u .w256) := ⟨"gcd",false,.none,
  .decl "a" true false x0 <|
  .decl "b" true false x2 <|
  .loop (.cmp .ne x0 (.lit 0)) .done gcdIter (.ret x1)⟩

abbrev Choose : Ctx := [("n",.word),("k",.word)]
abbrev ChooseIter : Ctx := ("i",.word)::("c",.word)::("t",.word)::Choose

def chooseIter : Cmd .word ChooseIter :=
  .decl "x" false false
    (.divExact (.bin .mul (.widen true x1) (.widen false (.parens (.bin .sub x3 x0))))
      (.widen false (.bin .add x0 (.lit 1)))) <|
  .assign r2 (.narrow x0) .done

def binomial : Fn Choose .word := ⟨"binomial",true,.inferred,
  .guard (.cmp .gt x1 x0) (.ret (.lit 0)) <|
  .decl "t" false false (.min x1 (.bin .sub x0 x1)) <|
  .decl (t := .word) "c" true true (.lit 1) <|
  .range (.lit 0) x1 "i" chooseIter (.ret x0)⟩

abbrev Multinomial : Ctx := [("counts",.view)]
abbrev MultiIter : Ctx := ("k",.word)::("r",.word)::("n",.word)::Multinomial

def multiIter : Cmd .word MultiIter :=
  .assign r2 (.checked .add x2 x0) <|
  .assign r1 (.checked .mul x1 (.binomial x2 x0)) .done

def multinomial : Fn Multinomial .word := ⟨"multinomial",true,.inferred,
  .decl (t := .word) "n" true true (.lit 0) <|
  .decl (t := .word) "r" true true (.lit 1) <|
  .each x2 "k" multiIter (.ret x0)⟩

end Kernels
end AtgCheck.Zig
