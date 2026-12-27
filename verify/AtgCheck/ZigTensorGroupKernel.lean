import AtgCheck.ZigTensorProductKernel

/-! Regrouping and cut flattening. The former folds digits in site
order within each group. The latter runs backward while updating
separate row and column strides. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}

abbrev GroupArgs : Env := Alloc ++ [("groups",.indices),("count",.word)]
abbrev GroupDims : Env := ("dims",.words)::GroupArgs
abbrev GroupFrom : Env := ("c",.words)::GroupDims
abbrev GroupTo : Env := ("d",.words)::GroupFrom
abbrev GroupOut : Env := ("out",.tensor)::GroupTo
abbrev GroupEntry : Env := ("x",.item)::("i",.word)::GroupOut
abbrev OrderArgs : Env := Alloc ++ [("order",.indices)]
abbrev OrderInv : Env := ("inv",.words)::OrderArgs
abbrev Cut : Env := Alloc ++ [("left",.indices)]
abbrev CutMask : Env := ("is_row",.flags)::Cut
abbrev CutRows : Env := ("rows",.word)::CutMask
abbrev CutOut : Env := ("out",.mat)::CutRows
abbrev CutEntry : Env := ("x",.item)::("i",.word)::CutOut
abbrev CutDigits : Env := ("k",.word)::("cs",.word)::("rs",.word)::("ci",.word)::
  ("ri",.word)::("j",.word)::CutEntry
abbrev CutDigit : Env := ("d",.word)::CutDigits

def groupStore : Code .tensor (("radix",.word)::("j",.word)::("g",.word)::GroupEntry) :=
  .write (.storeWord d₆ d₂ (.binary (.bin .add)
    (.binary (.bin .mul) (.binary .slot d₆ d₂) d₀) d₁)) .done

def groupEntry : Code .tensor GroupEntry :=
  .write (.decode (.unary .dims d₆) d₁ d₄) <|
  .write (.fillWords d₃ (.nat 0)) <|
  .triple false "radix" "j" "g" (.indices (.unary .dims d₆)) (.indices (.unary .frozen d₄))
    (.indices d₈) groupStore <|
  .write (.tSet d₂ (.unary .frozen d₃) d₀) .done

def groupLoop : Code .tensor GroupOut :=
  .zip true "x" "i" (.values (.unary .tData d₄)) .counter groupEntry (.ret d₀)

def groupStorage : Code .tensor GroupTo :=
  .bind "out" true (.tInit d₄ (.unary .frozen d₂)) <|
  .cleanup true (.tDeinit d₀) groupLoop

def group : Method GroupArgs .tensor := ⟨.tensor,"group",true,true,
  .bind "dims" false (.groupedShape d₁ (.unary .dims d₀) d₂ d₃) <|
  .cleanup false (.freeWords d₂ d₀) <|
  .bind "c" false (.allocWords d₂ (dim d₁)) <|
  .cleanup false (.freeWords d₃ d₀) <|
  .bind "d" false (.allocWords d₃ d₅) <|
  .cleanup false (.freeWords d₄ d₀) groupStorage⟩

def inverseLoop : Code .tensor OrderInv :=
  .zip false "j" "i" (.indices d₃) .counter
    (.write (.storeWord d₂ d₀ d₁) .done)
    (.tail (.group d₁ d₂ (.unary .frozen d₀) (.unary .countIndices d₃)))

def permute : Method OrderArgs .tensor := ⟨.tensor,"permute",true,true,
  .write (.attempt (.binary .permutation (dim d₀) d₂)) <|
  .bind "inv" false (.allocWords d₁ (.unary .countIndices d₂)) <|
  .cleanup false (.freeWords d₂ d₀) inverseLoop⟩

def cutSize : Code .mat (("d",.word)::("r",.boolean)::CutRows) :=
  .guard false d₁ (.update .mul (.next (.next .here)) d₀ .done) .done

def rowDigit : Code .mat CutDigit :=
  .update .add (.next (.next (.next (.next (.next .here)))))
    (.binary (.bin .mul) d₃ (.unary .group (.binary (.bin .mod) d₆ d₀))) <|
  .update .mul (.next (.next (.next .here))) d₀ .done

def colDigit : Code .mat CutDigit :=
  .update .add (.next (.next (.next (.next .here))))
    (.binary (.bin .mul) d₂ (.unary .group (.binary (.bin .mod) d₆ d₀))) <|
  .update .mul (.next (.next .here)) d₀ .done

def cutDigit : Code .mat CutDigits :=
  .update .sub .here (.nat 1) <|
  .decl "d" false false (.binary .word (.unary .dims d₁₁) d₀) <|
  .branch (.binary .flag d₁₁ d₁) rowDigit colDigit <|
  .update .div (.next (.next (.next (.next (.next (.next .here)))))) d₀ .done

def cutStore : Code .mat CutDigits := .write (.set d₈ d₄ d₃ d₆) .done

def cutEntry : Code .mat CutEntry :=
  .decl "j" true false d₁ <|
  .decl "ri" true true (.nat 0) <|
  .decl "ci" true true (.nat 0) <|
  .decl "rs" true true (.nat 1) <|
  .decl "cs" true true (.nat 1) <|
  .decl "k" true false (dim d₁₀) <|
  .loop (.binary (.cmp .ne) d₀ (.nat 0)) cutDigit cutStore

def cutLoop : Code .mat CutOut :=
  .zip true "x" "i" (.values (.unary .tData d₃)) .counter cutEntry (.ret d₀)

def cutStorage : Code .mat CutRows :=
  .bind "out" false (.init true d₃ d₀
    (.binary (.bin .div) (.unary .len (.unary .tData d₂)) d₀)) cutLoop

def cutRows : Code .mat CutMask :=
  .decl "rows" true true (.nat 1) <|
  .zip true "d" "r" (.indices (.unary .dims d₂)) (.flags d₁) cutSize cutStorage

def flatten : Method Cut .mat := ⟨.tensor,"flatten",true,true,
  .bind "is_row" false (.mask d₁ (dim d₀) d₂) <|
  .cleanup false (.freeFlags d₂ d₀) cutRows⟩

end Ten
end AtgCheck.Zig.Dense
