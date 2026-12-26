import AtgCheck.ZigScalarAlignment

/-! Exact source programs for construction, arithmetic and ordering
of reduced rational numbers in algebra.zig. -/
namespace AtgCheck.Zig.Scalar

scoped notation "s₀" => Term.read r0
scoped notation "s₁" => Term.read r1
scoped notation "s₂" => Term.read r2
scoped notation "s₃" => Term.read r3
scoped notation "s₄" => Term.read r4
scoped notation "s₅" => Term.read r5
scoped notation "s₆" => Term.read r6
scoped notation "s₇" => Term.read r7

namespace Fraction

abbrev N : Ctx := [("n",.i .w128)]
abbrev ND : Ctx := [("n",.i .w128),("d",.i .w128)]
abbrev Wide : Ctx := [("n",.i .w256),("d",.i .w256)]
abbrev A : Ctx := [("a",.rational)]
abbrev AB : Ctx := [("a",.rational),("b",.rational)]

def int : Method N Q := ⟨"int",true,false,
  .ret (.binary (.fraction false) s₀ (.lit 1))⟩

def init : Method ND Q := ⟨"init",true,true,
  .ret (.binary .normalized (.unary (.castI .implicit) s₀)
    (.unary (.castI .implicit) s₁))⟩

def quotient {Γ : Ctx} (x y : Term Γ (I .w256)) : Term Γ (I .w128) :=
  .unary (.castI .checked) (.binary (.int .divTrunc) x y)

def normalized : Method Wide Q := ⟨"normalized",false,true,
  .guard (.binary (.cmpI .eq) s₁ (.lit 0)) (.err .divisionByZero) <|
  .guard (.binary (.cmpI .eq) s₀ (.lit 0)) (.ret .qZero) <|
  .decl (t := .i .w256) "g" false true
    (.unary (.toI .intCast) (.binary .gcd (.unary .abs s₀) (.unary .abs s₁))) <|
  .decl (t := .i .w256) "signed" false false
    (.ite (.binary (.cmpI .lt) s₂ (.lit 0)) (.unary .neg s₀) s₀) <|
  .ret (.binary (.fraction true) (quotient s₂ s₀) (quotient s₃ s₀))⟩

def product {Γ : Ctx} (x y : Term Γ (I .w128)) : Term Γ (I .w256) :=
  .binary (.int .mul) (.unary (.castI .asTy) x) (.unary (.castI .implicit) y)

def crossA : Term AB (I .w256) := product (.unary .num s₀) (.unary .den s₁)
def crossB : Term AB (I .w256) := product (.unary .num s₁) (.unary .den s₀)
def dens : Term AB (I .w256) := product (.unary .den s₀) (.unary .den s₁)

def add : Method AB Q := ⟨"add",true,true,
  .ret (.binary .normalized (.binary (.int .add) crossA crossB) dens)⟩

def sub : Method AB Q := ⟨"sub",true,true,
  .ret (.binary .normalized (.binary (.int .sub) crossA crossB) dens)⟩

def mul : Method AB Q := ⟨"mul",true,true,
  .ret (.binary .normalized (product (.unary .num s₀) (.unary .num s₁)) dens)⟩

def div : Method AB Q := ⟨"div",true,true,
  .ret (.binary .normalized crossA (product (.unary .den s₀) (.unary .num s₁)))⟩

def neg : Method A Q := ⟨"neg",true,true,
  .ret (.binary (.fraction false) (.unary .negate (.unary .num s₀)) (.unary .den s₀))⟩

def eql : Method AB B := ⟨"eql",true,false,
  .ret (.and (.binary (.cmpI .eq) (.unary .num s₀) (.unary .num s₁))
    (.binary (.cmpI .eq) (.unary .den s₀) (.unary .den s₁)))⟩

def order : Method AB .ordering := ⟨"order",true,false,
  .ret (.binary .order crossA crossB)⟩

end Fraction
end AtgCheck.Zig.Scalar
