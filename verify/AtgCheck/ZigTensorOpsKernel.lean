import AtgCheck.ZigTensorKernel

/-! Raw tensor arithmetic loops. Scaling multiplies on the right.
The left inner-product argument passes through conjugation. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}

abbrev Scale : Env := Alloc ++ [("c",.item)]
abbrev Scaled : Env := ("out",.tensor)::Scale
abbrev Combine : Env := Args ++ [("minus",.boolean)]
abbrev Combined : Env := ("out",.tensor)::Combine
abbrev Acc : Env := ("acc",.item)::Pair

def scaleStore : Code .tensor (("y",.address)::("x",.item)::Scaled) :=
  .write (.through d₀ (.binary (.arithmetic .mul) d₁ d₅)) .done

def scaleLoop : Code .tensor Scaled :=
  .zip false "y" "x" (.addresses (.unary .tData d₀)) (.values (.unary .tData d₁)) scaleStore
    (.ret d₀)

def scale : Method Scale .tensor := ⟨.tensor,"scale",true,true,
  .bind "out" true (.tInit d₁ (.unary .dims d₀)) <|
  .cleanup true (.tDeinit d₀) scaleLoop⟩

def add : Method Args .tensor := ⟨.tensor,"add",true,true,
  .tail (.combine d₀ d₁ d₂ (.bool false))⟩

def sub : Method Args .tensor := ⟨.tensor,"sub",true,true,
  .tail (.combine d₀ d₁ d₂ (.bool true))⟩

def combineStore : Code .tensor (("z",.address)::("x",.item)::("y",.item)::Combined) :=
  .write (.through d₀ (.branch d₇ (.binary (.arithmetic .sub) d₁ d₂)
    (.binary (.arithmetic .add) d₁ d₂))) .done

def combineLoop : Code .tensor Combined :=
  .triple false "z" "x" "y" (.addresses (.unary .tData d₀)) (.values (.unary .tData d₁))
    (.values (.unary .tData d₃)) combineStore (.ret d₀)

def combine : Method Combine .tensor := ⟨.tensor,"combine",false,true,
  .guard false (.unary .not (.binary .sameShape d₀ d₂)) (.err .invalidShape) <|
  .bind "out" true (.tInit d₁ (.unary .dims d₀)) <|
  .cleanup true (.tDeinit d₀) combineLoop⟩

def accumulate : Code .item (("x",.item)::("y",.item)::Acc) :=
  .assign (.next (.next .here)) (.binary (.arithmetic .add) d₂
    (.binary (.arithmetic .mul) (.unary .conj d₀) d₁)) .done

def inner : Method Pair .item := ⟨.tensor,"inner",true,true,
  .guard false (.unary .not (.binary .sameShape d₀ d₁)) (.err .invalidShape) <|
  .decl "acc" true false .zero <|
  .zip false "x" "y" (.values (.unary .tData d₁)) (.values (.unary .tData d₂)) accumulate
    (.ret d₀)⟩

end Ten
end AtgCheck.Zig.Dense
