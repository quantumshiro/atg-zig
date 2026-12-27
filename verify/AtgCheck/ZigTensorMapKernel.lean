import AtgCheck.ZigTensorGroupKernel

/-! One local map and the ordered list of restrictions. Each
replacement first obtains a new owned result, then releases the
previous tensor and overwrites the local descriptor. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}

abbrev MapArgs : Env := Alloc ++ [("site",.word),("map",.mat)]
abbrev MapDims : Env := ("dims",.words)::MapArgs
abbrev MapStride : Env := ("stride",.word)::MapDims
abbrev MapOut : Env := ("out",.tensor)::MapStride
abbrev MapBlock : Env := ("block",.word)::MapOut
abbrev MapRow : Env := ("i",.word)::MapBlock
abbrev MapFactor : Env := ("c",.item)::("j",.word)::MapRow
abbrev MapInput : Env := ("from",.view)::MapFactor
abbrev MapOutput : Env := ("to",.view)::MapInput
abbrev Restriction : Env := Alloc ++ [("maps",.maps)]
abbrev Restricted : Env := ("out",.tensor)::Restriction
abbrev MapEntry : Env := ("map",.mat)::("i",.word)::Restricted

def mapStore : Code .tensor (("x",.item)::("v",.address)::MapOutput) :=
  .write (.through d₁ (.binary (.arithmetic .add) (.unary .deref d₁)
    (.binary (.arithmetic .mul) d₀ d₄))) .done

def mapWindow (t : Term Γ .tensor) (block rows i stride : Term Γ .word) : Term Γ .view :=
  .slice (.binary .drop (.unary .tData t)
    (.binary (.bin .mul)
      (.unary .group (.binary (.bin .add) (.binary (.bin .mul) block rows) i))
      stride)) (.nat 0) stride

def mapFactor : Code .tensor MapFactor :=
  .guard false (.binary .eql d₀ .zero) .again <|
  .decl "from" false false (mapWindow d₇ d₃ (.unary .cols d₁₀) d₁ d₅) <|
  .decl "to" false false (mapWindow d₅ d₄ (.unary .rows d₁₁) d₃ d₆) <|
  .zip false "x" "v" (.values d₁) (.addresses d₀) mapStore .done

def mapRow : Code .tensor MapRow :=
  .zip true "c" "j" (.values (.binary .row d₈ d₀)) .counter mapFactor .done

def mapBlock : Code .tensor MapBlock :=
  .each false "i" (.range (.nat 0) (.unary .rows d₇)) mapRow .done

def mapLoop : Code .tensor MapOut :=
  .each true "block" (.range (.nat 0)
    (.binary (.bin .div) (.unary .len (.unary .tData d₃))
      (.unary .group (.binary (.bin .mul) d₁ (.unary .cols d₆))))) mapBlock (.ret d₀)

def mapStorage : Code .tensor MapStride :=
  .bind "out" true (.tInit d₃ (.unary .frozen d₁)) <|
  .cleanup true (.tDeinit d₀) mapLoop

def mapDimensions : Code .tensor MapDims :=
  .write (.storeWord d₀ d₃ (.unary .rows d₄)) <|
  .decl "stride" false false
    (.unary .size (.binary .dropIndices d₀ (.binary (.bin .add) d₃ (.nat 1)))) mapStorage

def apply : Method MapArgs .tensor := ⟨.tensor,"apply",true,true,
  .guard false (.binary (.cmp .ge) d₂ (dim d₀)) (.err .invalidIndex) <|
  .guard false (.binary (.cmp .ne) (.unary .cols d₃) (.binary .word (.unary .dims d₀) d₂))
    (.err .invalidShape) <|
  .bind "dims" false (.dupe d₁ (.unary .dims d₀)) <|
  .cleanup false (.freeWords d₂ d₀) mapDimensions⟩

def mapEntry : Code .tensor MapEntry :=
  .bind "next" false (.applyMap d₂ d₄ d₁ d₀) <|
  .write (.tDeinit d₃) <|
  .assign (.next (.next (.next .here))) d₀ .done

def restrictLoop : Code .tensor Restricted :=
  .zip true "map" "i" (.maps d₃) .counter mapEntry (.ret d₀)

def restrict : Method Restriction .tensor := ⟨.tensor,"restrict",true,true,
  .guard false (.binary (.cmp .ne) (.unary .countMaps d₂) (dim d₀)) (.err .invalidShape) <|
  .bind "out" true (.tClone d₀ d₁) <|
  .cleanup true (.tDeinit d₀) restrictLoop⟩

end Ten
end AtgCheck.Zig.Dense
