import AtgCheck.ZigGenericSource

/-! Source programs for the exact generic arithmetic wrappers, the
square-and-multiply loop, primality checking, and prime-field methods.
The captured factory preludes are checked together with the methods. -/
namespace AtgCheck.Zig.Family
open Tokens Syntax

scoped notation "g₀" => Term.get Slot.here
scoped notation "g₁" => Term.get (Slot.next Slot.here)
scoped notation "g₂" => Term.get (Slot.next (Slot.next Slot.here))
scoped notation "g₃" => Term.get (Slot.next (Slot.next (Slot.next Slot.here)))

namespace Trial
abbrev N : Env := [("n",.nat .w32)]
abbrev DN : Env := ("d",.nat .w32)::N

def guard : Term N .boolean := .or (.binary (.cmp .lt) g₀ (.nat 2))
  (.binary (.cmp .eq) (.binary (.nat .mod) g₀ (.nat 2)) (.nat 0))

def live : Term DN .boolean := .binary (.cmp .le) g₀ (.binary (.nat .div) g₁ g₀)
def step : Code .boolean DN := .add .here (.nat 2) .done
def test : Code .boolean DN :=
  .guard (.binary (.cmp .eq) (.binary (.nat .mod) g₁ g₀) (.nat 0)) (.ret (.bool false)) .done

def isPrime : Method N .boolean := ⟨"isPrime",false,
  .guard guard (.ret (.binary (.cmp .eq) g₀ (.nat 2))) <|
  .decl (a := .nat .w32) "d" true (.nat 3) <|
  .loop live step test (.ret (.bool true))⟩
end Trial

namespace Residue
abbrev N : Env := [("n",.integer)]
abbrev A : Env := [("a",.field)]
abbrev AB : Env := [("a",.field),("b",.field)]

private def constant (name : String) (v : ℕ) :=
  publicConst name (ident "F") (node "struct_init_dot_two" ([".","{",".","v","="] ++ num v ++ ["}"]))

private def prelude := node "comptime" (["comptime"] ++ block
  [(builtin "@setEvalBranchQuota" (node "number_literal" ["300_000"]),true),
   (Syntax.when (Syntax.not (direct "isPrime" (ident "modulus")))
    (builtin "@compileError" (stringLit "PrimeField needs a prime modulus")),true)])

def context : Factory := (factory "PrimeField" "modulus" "u32",[prelude],
  [decl "F" false [] (builtin "@This" []),publicConst "prime" [] (ident "modulus"),
   constant "zero" 0,constant "one" 1,Scalar.member "v" (.u .w32)])

def int : Method N .field := ⟨"int",false,
  .ret (.unary .record (.binary .mod g₀ (.unary (.asI false) .modulus)))⟩

def eql : Method AB .boolean := ⟨"eql",false,
  .ret (.binary (.cmp .eq) (.unary .residue g₀) (.unary .residue g₁))⟩

def binary (op : Arithmetic) : Method AB .field := ⟨op.name,true,
  .ret (.unary .primeInt (.binary (.int op)
    (.unary (.asI true) (.unary .residue g₀)) (.unary (.asI false) (.unary .residue g₁))))⟩

def add := binary .add
def sub := binary .sub
def mul := binary .mul

def neg : Method A .field := ⟨"neg",true,
  .ret (.unary .primeInt (.unary .negateI (.unary (.asI true) (.unary .residue g₀))))⟩

def div : Method AB .field := ⟨"div",true,
  .guard (.binary (.cmp .eq) (.unary .residue g₁) (.nat 0)) (.err .divisionByZero) <|
  .ret (.binary .primeMul g₀ (.binary .primePow g₁
    (.unary .asWord (.binary (.nat .sub) .modulus (.nat 2)))))⟩
end Residue

namespace Ops
abbrev X : Env := [("x",.integer)]
abbrev A : Env := [("a",.data)]
abbrev V : Env := [("x",.data)]
abbrev AB : Env := [("a",.data),("b",.data)]
abbrev Base : Env := [("base",.data),("n",.nat .ptr)]
abbrev Power : Env := ("e",.nat .ptr)::("r",.data)::("x",.data)::Base

private def constant (name : String) (v : ℕ) :=
  publicConst name (ident "K") <|
    alt (boolOr (ident "integer") (ident "float")) (num v)
      (alt (ident "complex") (call (enumLit "init") (comma (num v) (num 0)))
        (field (ident "K") name))

def context : Factory := (factory "Ops" "K" "type",
  [decl "integer" false [] (equal typeInfo (enumLit "int")),
   decl "float" false [] (equal (ident "K") (ident "f64")),
   decl "complex" false [] (equal (ident "K") (ident "Complex"))],
  [constant "zero" 0,constant "one" 1,
   publicConst "approximate" [] (boolOr (ident "float") (ident "complex"))])

def fromInt : Method X .data := ⟨"fromInt",true,
  .guard (.flag .integer) (.ret (.unary .checkedCast g₀)) <|
  .guard (.flag .float) (.ret (.omitted .floatInt)) <|
  .guard (.flag .complex) (.ret (.omitted .complexInt)) <|
  .guard (.flag .dyadic) (.ret (.unary .dyadic g₀)) <|
  .ret (.unary .customInt g₀)⟩

def eql : Method AB .boolean := ⟨"eql",false,
  .guard (.or (.flag .integer) (.flag .float)) (.ret (.binary (.builtinEq .eq) g₀ g₁)) <|
  .guard (.flag .complex) (.ret (.omitted .complexEq)) <|
  .ret (.binary .customEq g₀ g₁)⟩

def check : Method V .data := ⟨"check",true,
  .guard (.and (.flag .float) (.omitted .floatTest)) .nonFinite <|
  .guard (.and (.flag .complex) (.omitted .complexTest)) .nonFinite <|
  .ret g₀⟩

def binary (op : Arithmetic) : Method AB .data := ⟨op.name,true,
  .guard (.flag .integer) (.ret (.binary (.checked op) g₀ g₁)) <|
  .guard (.flag .float) (.ret (.omitted (.floatBin op))) <|
  .guard (.flag .complex) (.ret (.omitted (.complexBin op))) <|
  .ret (.binary (.custom op) g₀ g₁)⟩

def add := binary .add
def sub := binary .sub
def mul := binary .mul

def neg : Method A .data := ⟨"neg",true,
  .guard (.flag .integer) (.ret (.unary .checkedNeg g₀)) <|
  .guard (.flag .float) (.ret (.omitted .floatNeg)) <|
  .guard (.flag .complex) (.ret (.omitted .complexNeg)) <|
  .ret (.unary .customNeg g₀)⟩

def signedDiv : Code .data AB :=
  .guard (.and (.and (.flag .signed) (.binary (.builtinEq .eq) g₁ .minusOne))
    (.binary (.builtinEq .eq) g₀ .minInt)) (.err .overflow) <|
  .guard (.binary (.builtinEq .ne) (.binary .rem g₀ g₁) .numZero) (.err .nonExactDivision) <|
  .ret (.binary .divTrunc g₀ g₁)

def largerDiv : Code .data AB :=
  .guard (.flag .float) (.ret (.omitted .floatDiv)) <|
  .guard (.flag .complex) .complexDiv <|
  .ret (.binary .customDiv g₀ g₁)

def div : Method AB .data := ⟨"div",true,
  .guard (.binary .eql g₁ .zero) (.err .divisionByZero) <|
  .guard (.flag .integer) signedDiv largerDiv⟩

def live : Term Power .boolean := .binary (.cmp .ne) g₀ (.nat 0)
def useBit : Term Power .boolean :=
  .binary (.cmp .ne) (.binary (.nat .bitAnd) g₀ (.nat 1)) (.nat 0)
def square : Code .data Power :=
  .guard live (.assign (.next (.next .here)) (.binary .mul g₂ g₂) .done) .done
def step : Code .data Power :=
  .guard useBit (.assign (.next .here) (.binary .mul g₁ g₂) .done) (.halve .here square)
def loop : Code .data Power := .loop live .done step (.ret g₁)
def pow : Method Base .data := ⟨"pow",true,
  .decl "x" false g₀ <|
  .decl "r" false .one <|
  .decl "e" false g₃ loop⟩

def conj : Method V .data := ⟨"conj",false,
  .guard (.flag .complex) (.ret (.unary .conjugate g₀)) <|
  .guard (.and (.and (.unary .not (.flag .float)) (.unary .not (.flag .integer)))
    (.flag .hasConjugate)) (.ret (.unary .conjugate g₀)) <|
  .ret g₀⟩
end Ops

end AtgCheck.Zig.Family
