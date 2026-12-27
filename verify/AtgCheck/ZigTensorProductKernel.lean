import AtgCheck.ZigTensorOpsKernel

/-! Sitewise tensor products and direct sums. The reverse digit
loop maintains both input offsets and their suffix strides. The
two summands are copied through one shared temporary index buffer. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}

abbrev Dim : Env := ("dims",.words)::Args
abbrev Product : Env := ("out",.tensor)::Dim
abbrev Factor : Env := ("v",.address)::("i",.word)::Product
abbrev DigitsEnv : Env := ("k",.word)::("sy",.word)::("sx",.word)::
  ("iy",.word)::("ix",.word)::("j",.word)::Factor
abbrev Cursor : Env := ("c",.words)::Dim
abbrev Sum : Env := ("out",.tensor)::Cursor
abbrev Block : Env := ("t",.tensor)::("block",.word)::Sum
abbrev Summand : Env := ("x",.item)::("i",.word)::Block

def dim (x : Term Γ .tensor) : Term Γ .word := .unary .countIndices (.unary .dims x)

def makeDimension (op : Checked) (Γ : Env) :
    Code .tensor (("d",.position)::("x",.word)::("y",.word)::Γ) :=
  .write (.index d₀ (.binary (.checked op) d₁ d₂)) .done

def productDigit : Code .tensor DigitsEnv :=
  .update .sub .here (.nat 1) <|
  .decl "r" false false (.binary (.bin .mod) d₅ (.binary .slot d₉ d₀)) <|
  .update .add (.next (.next (.next (.next (.next .here))))) (.binary (.bin .mul) d₃
    (.unary .group (.binary (.bin .div) d₀ (.binary .word (.unary .dims d₁₃) d₁)))) <|
  .update .add (.next (.next (.next (.next .here)))) (.binary (.bin .mul) d₂
    (.unary .group (.binary (.bin .mod) d₀ (.binary .word (.unary .dims d₁₃) d₁)))) <|
  .update .mul (.next (.next (.next .here))) (.binary .word (.unary .dims d₁₁) d₁) <|
  .update .mul (.next (.next .here)) (.binary .word (.unary .dims d₁₃) d₁) <|
  .update .div (.next (.next (.next (.next (.next (.next .here)))))) (.binary .slot d₁₀ d₁) .done

def productStore : Code .tensor DigitsEnv :=
  .write (.through d₆ (.binary (.arithmetic .mul)
    (.binary .index (.unary .tData d₁₀) d₄) (.binary .index (.unary .tData d₁₂) d₃))) .done

def productEntry : Code .tensor Factor :=
  .decl "j" true false d₁ <|
  .decl "ix" true true (.nat 0) <|
  .decl "iy" true true (.nat 0) <|
  .decl "sx" true true (.nat 1) <|
  .decl "sy" true true (.nat 1) <|
  .decl "k" true false (.unary .countWords d₈) <|
  .loop (.binary (.cmp .ne) d₀ (.nat 0)) productDigit productStore

def productLoop : Code .tensor Product :=
  .zip true "v" "i" (.addresses (.unary .tData d₀)) .counter productEntry (.ret d₀)

def productStorage : Code .tensor Dim :=
  .bind "out" true (.tInit d₂ (.unary .frozen d₀)) <|
  .cleanup true (.tDeinit d₀) productLoop

def productDimensions : Code .tensor Dim :=
  .triple false "d" "x" "y" (.positions d₀) (.indices (.unary .dims d₁))
    (.indices (.unary .dims d₃)) (makeDimension .mul Dim) productStorage

def product : Method Args .tensor := ⟨.tensor,"product",true,true,
  .guard false (.binary (.cmp .ne) (dim d₀) (dim d₂)) (.err .invalidShape) <|
  .bind "dims" false (.allocWords d₁ (dim d₀)) <|
  .cleanup false (.freeWords d₂ d₀) productDimensions⟩

def offset : Code .tensor Summand :=
  .zip false "j" "d" (.positions d₅) (.indices (.unary .dims d₇))
    (.write (.offset d₀ d₁) .done) .done

def sumEntry : Code .tensor Summand :=
  .write (.decode (.unary .dims d₂) d₁ d₅) <|
  .guard true (.binary (.cmp .eq) d₃ (.nat 1)) offset <|
  .write (.tSet d₄ (.unary .frozen d₅) d₀) .done

def sumBlock : Code .tensor Block :=
  .zip true "x" "i" (.values (.unary .tData d₀)) .counter sumEntry .done

def sumLoop : Code .tensor Sum :=
  .zip false "t" "block" (.two d₃ d₅) .counter sumBlock (.ret d₀)

def sumStorage : Code .tensor Cursor :=
  .bind "out" true (.tInit d₃ (.unary .frozen d₁)) <|
  .cleanup true (.tDeinit d₀) sumLoop

def sumDimensions : Code .tensor Cursor :=
  .triple false "d" "x" "y" (.positions d₁) (.indices (.unary .dims d₂))
    (.indices (.unary .dims d₄)) (makeDimension .add Cursor) sumStorage

def directSum : Method Args .tensor := ⟨.tensor,"directSum",true,true,
  .guard false (.either (.binary (.cmp .ne) (dim d₀) (dim d₂))
    (.binary (.cmp .eq) (dim d₀) (.nat 0))) (.err .invalidShape) <|
  .bind "dims" false (.allocWords d₁ (dim d₀)) <|
  .cleanup false (.freeWords d₂ d₀) <|
  .bind "c" false (.allocWords d₂ (.unary .countWords d₀)) <|
  .cleanup false (.freeWords d₃ d₀) sumDimensions⟩

end Ten
end AtgCheck.Zig.Dense
