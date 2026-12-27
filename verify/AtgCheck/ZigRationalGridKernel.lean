import AtgCheck.ZigRationalKernel

/-! Source programs for exact grid membership, conversion to
dyadics and nearest-even binary rounding. Locals retain their source
widths throughout both arithmetic loops. -/
namespace AtgCheck.Zig.Scalar.Fraction

def powerTest : Term A (I .w128) :=
  .binary (.int .bitAnd) (.unary .den s₀) <|
    .parens (.binary (.int .sub) (.unary .den s₀) (.lit 1))

def inversePower : Term A (I .w32) :=
  .unary .neg (.unary (.countI .asTy) (.unary .ctz (.unary .den s₀)))

def toDyadic : Method A D := ⟨"toDyadic",true,true,
  .guard (.binary (.cmpI .ne) powerTest (.lit 0)) (.err .notDyadic) <|
  .ret (.binary .init (.unary .num s₀) inversePower)⟩

abbrev Bits : Ctx := [("a",.rational),("bits",.u .w7)]
abbrev Scaled : Ctx := ("n",.i .w256)::Bits
abbrev Divided : Ctx := ("q",.i .w256)::Scaled
abbrev Doubled : Ctx := ("r2",.i .w256)::Divided
abbrev Rounded : Ctx := ("rounded",.i .w256)::Doubled

def enlarged : Term Bits (I .w256) :=
  .binary .shl (.unary (.castI .asTy) (.unary .num s₀)) (.unary (.castU .implicit) s₁)

def floor : Term Scaled (I .w256) :=
  .binary (.int .divFloor) s₀ (.unary (.castI .implicit) (.unary .den s₁))

def doubled : Term Divided (I .w256) :=
  .binary (.int .mul) (.lit 2)
    (.binary (.int .mod) s₁ (.unary (.castI .implicit) (.unary .den s₂)))

def cmpRem (op : Cmp) : Term Doubled B :=
  .binary (.cmpI op) s₀ (.unary (.castI .implicit) (.unary .den s₃))

def oddTest : Term Doubled B :=
  .binary (.cmpI .ne) (.binary (.int .bitAnd) s₁ (.lit 1)) (.lit 0)

def increment : Term Doubled B :=
  .or (cmpRem .gt) (.parens (.and (cmpRem .eq) oddTest))

def rounded : Term Doubled (I .w256) :=
  .binary (.int .add) s₁ (.unary .boolI increment)

def roundBack : Code D Rounded :=
  .ret (.binary (.normalize true) s₀ (.unary .neg (.unary (.toI .asTy) s₅)))

def roundBinary : Method Bits D := ⟨"roundBinary",true,true,
  .decl (t := .i .w256) "n" false false enlarged <|
  .decl (t := .i .w256) "q" false false floor <|
  .decl (t := .i .w256) "r2" false false doubled <|
  .decl (t := .i .w256) "rounded" false false rounded roundBack⟩

abbrev Grid : Ctx := [("a",.rational),("radix",.u .w32),("e",.i .w64)]
abbrev Positive : Ctx := ("i",.i .w64)::("n",.u .w128)::Grid
abbrev Negative : Ctx := ("k",.u .w64)::("d",.u .w128)::Grid
abbrev Cancel : Ctx := ("g",.u .w128)::Negative

def posCond : Term Positive B := .binary (.cmpI .lt) s₀ s₄
def posInc : Code B Positive := .updateI r0 .add (.lit 1) .done
def posRadix : Term Positive (U .w128) := .unary (.castU .implicit) s₃

def posBody : Code B Positive :=
  .guard (.binary (.cmpU .ne) (.binary (.nat .mod) s₁ posRadix) (.nat 0)) (.ret (.bool false)) <|
  .updateU r1 .div posRadix .done

def posLoop : Code B Positive := .loop posCond posInc posBody (.ret (.bool true))

def nonnegative : Code B Grid :=
  .guard (.binary (.cmpI .ne) (.unary .den s₀) (.lit 1)) (.ret (.bool false)) <|
  .decl (t := .u .w128) "n" true false (.unary .abs (.unary .num s₀)) <|
  .decl (t := .i .w64) "i" true true (.lit 0) posLoop

def negCond : Term Negative B :=
  .and (.binary (.cmpU .ne) s₁ (.nat 1)) (.binary (.cmpU .gt) s₀ (.nat 0))

def negInc : Code B Negative := .updateU r0 .sub (.nat 1) .done

def common : Term Negative (U .w128) :=
  .unary (.castU .intCast) (.binary .gcd (.unary (.castU .implicit) s₁)
    (.unary (.castU .implicit) s₃))

def cancel : Code B Cancel :=
  .guard (.binary (.cmpU .eq) s₀ (.nat 1)) (.ret (.bool false)) <|
  .updateU r2 .div s₀ .done

def negBody : Code B Negative := .decl (t := .u .w128) "g" false true common cancel

def negLoop : Code B Negative :=
  .loop negCond negInc negBody (.ret (.binary (.cmpU .eq) s₁ (.nat 1)))

def negative : Code B Grid :=
  .decl (t := .u .w128) "d" true true (.unary (.toU .intCast) (.unary .den s₀)) <|
  .decl (t := .u .w64) "k" true false (.unary .abs s₃) negLoop

def multiple : Method Grid B := ⟨"multiple",true,false,
  .guard (.binary (.cmpU .lt) s₁ (.nat 2)) (.ret (.bool false)) <|
  .guard (.binary (.cmpI .eq) (.unary .num s₀) (.lit 0)) (.ret (.bool true)) <|
  .guard (.binary (.cmpI .ge) s₂ (.lit 0)) nonnegative negative⟩

end AtgCheck.Zig.Scalar.Fraction
