import AtgCheck.ZigRationalKernel

/-! Concrete source programs for every exact method of Dyadic in
algebra.zig, including the checked casts and the early gap test. -/
namespace AtgCheck.Zig.Scalar.Dyad

abbrev E : Ctx := [("exp",.i .w32)]
abbrev ME : Ctx := [("m",.i .w128),("exp",.i .w32)]
abbrev Wide : Ctx := [("m",.i .w256),("exp",.i .w64)]
abbrev A : Ctx := [("a",.dyadic)]
abbrev AE : Ctx := [("a",.dyadic),("e",.i .w64)]
abbrev AB : Ctx := [("a",.dyadic),("b",.dyadic)]
abbrev ABM : Ctx := [("a",.dyadic),("b",.dyadic),("minus",.boolean)]

def init : Method ME D := ⟨"init",true,true,
  .ret (.binary (.normalize false) (.unary (.castI .implicit) s₀)
    (.unary (.castI .implicit) s₁))⟩

def pow2 : Method E D := ⟨"pow2",true,false,
  .ret (.binary (.dyadic false) (.lit 1) s₀)⟩

def normalize : Method Wide D := ⟨"normalize",false,true,
  .guard (.binary (.cmpI .eq) s₀ (.lit 0)) (.ret .dZero) <|
  .decl (t := .u .w8) "t" false true
    (.unary (.countU .intCast) (.unary .ctz s₀)) <|
  .ret (.binary (.dyadic true)
    (.unary (.castI .checked) (.binary .shr s₁ s₀))
    (.unary (.castI .checked) (.binary (.int .add) s₂ (.unary (.toI .implicit) s₀))))⟩

def add : Method AB D := ⟨"add",true,true,.ret (.binary (.combine false) s₀ s₁)⟩
def sub : Method AB D := ⟨"sub",true,true,.ret (.binary (.combine true) s₀ s₁)⟩

def shift {Γ : Ctx} (x : Term Γ D) (e : Term Γ (I .w64)) : Term Γ (I .w256) :=
  .binary .shl (.unary (.castI .asTy) (.unary .mantissa x)) <|
    .unary (.toU .intCast) (.binary (.int .sub) (.unary (.castI .implicit) (.unary .exponent x)) e)

def combine : Method ABM D := ⟨"combine",false,true,
  .guard (.binary (.cmpI .eq) (.unary .mantissa s₁) (.lit 0)) (.ret s₀) <|
  .guard (.binary (.cmpI .eq) (.unary .mantissa s₀) (.lit 0))
    (.ret (.ite s₂ (.unary .dyNeg s₁) s₁)) <|
  .decl (t := .i .w64) "e" false true
    (.unary (.castI .implicit) (.binary (.int .min) (.unary .exponent s₀) (.unary .exponent s₁))) <|
  .guard (.binary (.cmpI .ge) (.binary (.int .sub)
    (.unary (.castI .asTy) (.binary (.int .max) (.unary .exponent s₁) (.unary .exponent s₂))) s₀)
      (.lit 128)) (.err .overflow) <|
  .decl (t := .i .w256) "lhs" false false (shift s₁ s₀) <|
  .decl (t := .i .w256) "rhs" false false (shift s₃ s₁) <|
  .ret (.binary (.normalize false)
    (.ite s₅ (.binary (.int .sub) s₁ s₀) (.binary (.int .add) s₁ s₀)) s₂)⟩

def neg : Method A D := ⟨"neg",true,true,
  .ret (.binary (.dyadic false)
    (.unary .negate (.unary .mantissa s₀)) (.unary .exponent s₀))⟩

def exps (op : Integer) : Term AB (I .w64) :=
  .binary (.int op) (.unary (.castI .asTy) (.unary .exponent s₀))
    (.unary (.castI .implicit) (.unary .exponent s₁))

def mul : Method AB D := ⟨"mul",true,true,
  .ret (.binary (.normalize false)
    (Fraction.product (.unary .mantissa s₀) (.unary .mantissa s₁)) (exps .add))⟩

def div : Method AB D := ⟨"div",true,true,
  .guard (.binary (.cmpI .eq) (.unary .mantissa s₁) (.lit 0)) (.err .divisionByZero) <|
  .guard (.binary (.cmpI .ne)
    (.binary (.int .rem) (.unary .mantissa s₀) (.unary .mantissa s₁)) (.lit 0))
      (.err .nonExactDivision) <|
  .ret (.binary (.normalize false)
    (.unary (.castI .implicit) (.binary (.int .divTrunc) (.unary .mantissa s₀)
      (.unary .mantissa s₁))) (exps .sub))⟩

def eql : Method AB B := ⟨"eql",true,false,
  .ret (.and (.binary (.cmpI .eq) (.unary .mantissa s₀) (.unary .mantissa s₁))
    (.binary (.cmpI .eq) (.unary .exponent s₀) (.unary .exponent s₁)))⟩

def multiple : Method AE B := ⟨"multiple",true,false,
  .ret (.or (.binary (.cmpI .eq) (.unary .mantissa s₀) (.lit 0))
    (.binary (.cmpI .ge) (.unary (.castI .implicit) (.unary .exponent s₀)) s₁))⟩

def denominatorBits : Method A (U .w32) := ⟨"denominatorBits",true,false,
  .ret (.ite (.binary (.cmpI .lt) (.unary .exponent s₀) (.lit 0))
    (.unary .abs (.unary .exponent s₀)) (.nat 0))⟩

def logAbsCeil : Method A .optional := ⟨"logAbsCeil",true,false,
  .guard (.binary (.cmpI .eq) (.unary .mantissa s₀) (.lit 0)) (.ret .null) <|
  .ret (.unary .some (.binary (.int .sub)
    (.binary (.int .add) (.unary (.castI .asTy) (.unary .exponent s₀)) (.lit 128))
    (.unary (.countI .asTy) (.unary .clz
      (.binary (.nat .sub) (.unary .abs (.unary .mantissa s₀)) (.nat 1))))))⟩

def height : Method A (U .w32) := ⟨"height",true,false,
  .ret (.unary (.toU .intCast) (.binary (.int .max)
    (.unary (.toI .asTy) (.unary .bits s₀))
    (.unary .defaultZero (.unary .ceiling s₀))))⟩

def toRational : Method A Q := ⟨"toRational",true,true,
  .guard (.or (.binary (.cmpI .gt) (.unary .exponent s₀) (.lit 127))
    (.binary (.cmpI .lt) (.unary .exponent s₀) (.unary .neg (.lit 126)))) (.err .overflow) <|
  .guard (.binary (.cmpI .lt) (.unary .exponent s₀) (.lit 0))
    (.ret (.binary (.fraction false) (.unary .mantissa s₀)
      (.binary .shl (.unary (.castI (u := .w128) .asTy) (.lit 1))
        (.unary (.toU .intCast) (.unary .neg (.unary .exponent s₀)))))) <|
  .ret (.unary .rationalInt (.unary (.castI .checked)
    (.binary .shl (.unary (.castI (v := .w256) .asTy) (.unary .mantissa s₀))
      (.unary (.toU .intCast) (.unary .exponent s₀)))))⟩

end AtgCheck.Zig.Scalar.Dyad
