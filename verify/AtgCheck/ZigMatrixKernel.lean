import AtgCheck.ZigDenseContext

/-! Dense matrix source programs. The environments list arguments
and loop captures in the same order as the original declaration. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e : Mat}

abbrev Build : Env := [("allocator",.allocator),("rows",.word),("cols",.word)]
abbrev Input : Env := [("a",.allocator),("m",.word),("n",.word),("values",.values)]
abbrev Alloc : Env := [("self",.mat),("a",.allocator)]
abbrev Pointer : Env := [("self",.matRef)]
abbrev I : Env := [("self",.mat),("i",.word)]
abbrev IJ : Env := I ++ [("j",.word)]
abbrev IJX : Env := IJ ++ [("x",.item)]
abbrev Pair : Env := [("self",.mat),("other",.mat)]
abbrev Square : Env := [("a",.allocator),("n",.word)]
abbrev Sub : Env := Alloc ++ [("rows",.indices),("cols",.indices)]
abbrev Args : Env := Alloc ++ [("b",.mat)]

def init : Method Build .mat := ⟨.matrix,"init",true,true,
  .bind "data" false (.alloc d₀ (.binary (.checked .mul) d₁ d₂)) <|
  .write (.fill d₀ .zero) <|
  .ret (.matrix d₁ d₂ d₃ d₀)⟩

def fromSlice : Method Input .mat := ⟨.matrix,"fromSlice",true,true,
  .guard false (.binary (.cmp .ne) (.binary (.checked .mul) d₁ d₂) (.unary .countValues d₃))
    (.err .invalidShape) <|
  .bind "out" false (.init false d₀ d₁ d₂) <|
  .write (.copy (.unary .data d₀) d₄) <|
  .ret d₀⟩

def clone : Method Alloc .mat := ⟨.matrix,"clone",true,true,
  .tail (.fromSlice d₁ (.unary .rows d₀) (.unary .cols d₀)
    (.unary .readonly (.unary .data d₀)))⟩

def deinit : Method Pointer .unit := ⟨.matrix,"deinit",true,false,
  .write (.free (.unary .allocator (.unary .mat d₀)) (.unary .data (.unary .mat d₀))) <|
  .poisonM .here .done⟩

def row : Method I .view := ⟨.matrix,"row",true,false,
  .write (.guard (.binary (.cmp .lt) d₁ (.unary .rows d₀))) <|
  .ret (.slice (.binary .drop (.unary .data d₀)
    (.binary (.bin .mul) d₁ (.unary .cols d₀))) (.nat 0) (.unary .cols d₀))⟩

def get : Method IJ .item := ⟨.matrix,"get",true,false,
  .ret (.binary .index (.binary .row d₀ d₁) d₂)⟩

def set : Method IJX .unit := ⟨.matrix,"set",true,false,
  .write (.store (.binary .row d₀ d₁) d₂ d₃) .done⟩

def mismatch (x y : Term Γ .mat) : Term Γ .boolean :=
  .either (.binary (.cmp .ne) (.unary .rows x) (.unary .rows y))
    (.binary (.cmp .ne) (.unary .cols x) (.unary .cols y))

def unequal : Code .boolean (("x",.item)::("y",.item)::Pair) :=
  .guard false (.unary .not (.binary .eql d₀ d₁)) (.ret (.bool false)) .done

def eql : Method Pair .boolean := ⟨.matrix,"eql",true,false,
  .guard false (mismatch d₀ d₁) (.ret (.bool false)) <|
  .zip false "x" "y" (.values (.unary .data d₀)) (.values (.unary .data d₁)) unequal
    (.ret (.bool true))⟩

def identity : Method Square .mat := ⟨.matrix,"identity",true,true,
  .bind "out" true (.init false d₀ d₁ d₁) <|
  .each false "i" (.range (.nat 0) d₂) (.write (.set d₁ d₀ d₀ .one) .done) (.ret d₀)⟩

abbrev Transpose : Env := ("out",.mat)::Alloc

def transposeRow : Code .mat (("i",.word)::Transpose) :=
  .zip true "x" "j" (.values (.binary .row d₂ d₀)) .counter
    (.write (.set d₃ d₁ d₂ d₀) .done) .done

def transpose : Method Alloc .mat := ⟨.matrix,"transpose",true,true,
  .bind "out" false (.init false d₁ (.unary .cols d₀) (.unary .rows d₀)) <|
  .each false "i" (.range (.nat 0) (.unary .rows d₁)) transposeRow (.ret d₀)⟩

abbrev Selected : Env := ("out",.mat)::Sub

def selectRow : Code .mat (("i",.word)::("ii",.word)::Selected) :=
  .zip true "j" "jj" (.indices d₆) .counter
    (.write (.set d₄ d₃ d₁ (.get d₅ d₂ d₀)) .done) .done

def selection : Code .mat Sub :=
  .bind "out" false (.init false d₁ (.unary .countIndices d₂) (.unary .countIndices d₃)) <|
  .zip false "i" "ii" (.indices d₃) .counter selectRow (.ret d₀)

def submatrix : Method Sub .mat := ⟨.matrix,"submatrix",true,true,
  .each false "i" (.indices d₂)
    (.guard false (.binary (.cmp .ge) d₀ (.unary .rows d₁)) (.err .invalidIndex) .done) <|
  .each false "j" (.indices d₃)
    (.guard false (.binary (.cmp .ge) d₀ (.unary .cols d₁)) (.err .invalidIndex) .done) selection⟩

def swapRows : Method IJ .unit := ⟨.matrix,"swapRows",false,false,
  .guard false (.binary (.cmp .ne) d₁ d₂)
    (.zip false "x" "y" (.addresses (.binary .row d₀ d₁)) (.addresses (.binary .row d₀ d₂))
      (.write (.swap d₀ d₁) .done) .done) .done⟩

end Mtx
end AtgCheck.Zig.Dense
