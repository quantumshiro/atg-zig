import AtgCheck.ZigDenseContext

/-! Source declarations of the dense tensor storage primitives.
A tensor owns both the duplicated list of dimensions and the
separately allocated row-major entry buffer. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}

abbrev Build : Env := [("a",.allocator),("dims",.indices)]
abbrev Input : Env := Build ++ [("values",.values)]
abbrev Alloc : Env := [("self",.tensor),("a",.allocator)]
abbrev Pointer : Env := [("self",.tensorRef)]
abbrev Coordinates : Env := [("self",.tensor),("coords",.indices)]
abbrev SetArgs : Env := Coordinates ++ [("x",.item)]
abbrev Pair : Env := [("self",.tensor),("b",.tensor)]
abbrev Single : Env := [("self",.tensor)]
abbrev Args : Env := Alloc ++ [("b",.tensor)]

def init : Method Build .tensor := ⟨.tensor,"init",true,true,
  .decl "len" false false (.unary .size d₁) <|
  .bind "shape" false (.dupe d₁ d₂) <|
  .cleanup true (.freeWords d₂ d₀) <|
  .bind "data" false (.alloc d₂ d₁) <|
  .write (.fill d₀ .zero) <|
  .ret (.tensor d₃ (.unary .frozen d₁) d₀)⟩

def fromSlice : Method Input .tensor := ⟨.tensor,"fromSlice",true,true,
  .guard false (.binary (.cmp .ne) (.unary .size d₁) (.unary .countValues d₂))
    (.err .invalidShape) <|
  .bind "out" false (.tInit d₀ d₁) <|
  .write (.copy (.unary .tData d₀) d₃) <|
  .ret d₀⟩

def clone : Method Alloc .tensor := ⟨.tensor,"clone",true,true,
  .tail (.tFromSlice d₁ (.unary .dims d₀) (.unary .readonly (.unary .tData d₀)))⟩

def deinit : Method Pointer .unit := ⟨.tensor,"deinit",true,false,
  .write (.freeIndices (.unary .tAllocator (.unary .tensor d₀))
    (.unary .dims (.unary .tensor d₀))) <|
  .write (.free (.unary .tAllocator (.unary .tensor d₀))
    (.unary .tData (.unary .tensor d₀))) <|
  .poisonT .here .done⟩

def get : Method Coordinates .item := ⟨.tensor,"get",true,true,
  .ret (.binary .index (.unary .tData d₀) (.binary .encode (.unary .dims d₀) d₁))⟩

def set : Method SetArgs .unit := ⟨.tensor,"set",true,true,
  .write (.store (.unary .tData d₀) (.binary .encode (.unary .dims d₀) d₁) d₂) .done⟩

def sameShape : Method Pair .boolean := ⟨.tensor,"sameShape",true,false,
  .ret (.binary .same (.unary .dims d₀) (.unary .dims d₁))⟩

def unequal : Code .boolean (("x",.item)::("y",.item)::Pair) :=
  .guard false (.unary .not (.binary .eql d₀ d₁)) (.ret (.bool false)) .done

def eql : Method Pair .boolean := ⟨.tensor,"eql",true,false,
  .guard false (.unary .not (.binary .sameShape d₀ d₁)) (.ret (.bool false)) <|
  .zip false "x" "y" (.values (.unary .tData d₀)) (.values (.unary .tData d₁)) unequal
    (.ret (.bool true))⟩

abbrev Count : Env := ("count",.word)::Single

def updateCount : Code .word (("x",.item)::Count) :=
  .update .add (.next .here) (.unary .count (.unary .not (.binary .eql d₀ .zero))) .done

def supportSize : Method Single .word := ⟨.tensor,"supportSize",true,false,
  .decl "count" true true (.nat 0) <|
  .each false "x" (.values (.unary .tData d₁)) updateCount (.ret d₀)⟩

end Ten
end AtgCheck.Zig.Dense
