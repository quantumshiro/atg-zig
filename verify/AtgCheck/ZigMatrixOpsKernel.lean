import AtgCheck.ZigMatrixKernel

/-! Matrix arithmetic loop nests. Pointer captures always carry
the address of the current output slot. The matrix product first
tests the left entry for zero, just as in the source. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e : Mat}

abbrev Out : Env := ("out",.mat)::Args
abbrev Head : Env := ("i",.word)::Out
abbrev Factor : Env := ("x",.item)::("k",.word)::Head
abbrev Left : Env := ("x",.item)::("j",.word)::Head
abbrev Right : Env := ("p",.word)::Left

def sumStore : Code .mat (("x",.item)::("y",.item)::("z",.address)::Out) :=
  .write (.through d₂ (.binary (.arithmetic .add) d₀ d₁)) .done

def sumLoop : Code .mat Out :=
  .triple false "x" "y" "z" (.values (.unary .data d₁)) (.values (.unary .data d₃))
    (.addresses (.unary .data d₀)) sumStore (.ret d₀)

def add : Method Args .mat := ⟨.matrix,"add",true,true,
  .guard false (mismatch d₀ d₂) (.err .invalidShape) <|
  .bind "out" true (.init false d₁ (.unary .rows d₀) (.unary .cols d₀)) <|
  .cleanup true (.deinit d₀) sumLoop⟩

def accumulate : Code .mat (("y",.item)::("z",.address)::Factor) :=
  .write (.through d₁ (.binary (.arithmetic .add) (.unary .deref d₁)
    (.binary (.arithmetic .mul) d₂ d₀))) .done

def multiplyEntry : Code .mat Factor :=
  .guard false (.binary .eql d₀ .zero) .again <|
  .zip false "y" "z" (.values (.binary .row d₆ d₁)) (.addresses (.binary .row d₃ d₂))
    accumulate .done

def multiplyRow : Code .mat Head :=
  .zip true "x" "k" (.values (.binary .row d₂ d₀)) .counter multiplyEntry .done

def multiplyLoop : Code .mat Out :=
  .each false "i" (.range (.nat 0) (.unary .rows d₁)) multiplyRow (.ret d₀)

def mul : Method Args .mat := ⟨.matrix,"mul",true,true,
  .guard false (.binary (.cmp .ne) (.unary .cols d₀) (.unary .rows d₂)) (.err .invalidShape) <|
  .bind "out" true (.init false d₁ (.unary .rows d₀) (.unary .cols d₂)) <|
  .cleanup true (.deinit d₀) multiplyLoop⟩

def blockEntry : Code .mat (("y",.item)::("q",.word)::Right) :=
  .write (.set d₆
    (.binary (.bin .add) (.binary (.bin .mul) d₅ (.unary .rows d₉)) d₂)
    (.binary (.bin .add) (.binary (.bin .mul) d₄ (.unary .cols d₉)) d₁)
    (.binary (.arithmetic .mul) d₃ d₀)) .done

def blockRow : Code .mat Right :=
  .zip true "y" "q" (.values (.binary .row d₇ d₀)) .counter blockEntry .done

def blockScale : Code .mat Left :=
  .each false "p" (.range (.nat 0) (.unary .rows d₆)) blockRow .done

def blocks : Code .mat Head :=
  .zip true "x" "j" (.values (.binary .row d₂ d₀)) .counter blockScale .done

def blockLoop : Code .mat Out :=
  .each false "i" (.range (.nat 0) (.unary .rows d₁)) blocks (.ret d₀)

def kronecker : Method Args .mat := ⟨.matrix,"kronecker",true,true,
  .bind "out" true (.init false d₁
    (.binary (.checked .mul) (.unary .rows d₀) (.unary .rows d₂))
    (.binary (.checked .mul) (.unary .cols d₀) (.unary .cols d₂))) <|
  .cleanup true (.deinit d₀) blockLoop⟩

end Mtx
end AtgCheck.Zig.Dense
