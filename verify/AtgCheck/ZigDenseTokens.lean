import AtgCheck.ZigDenseEval
import AtgCheck.ZigGenericTokens

/-! Dense declaration and expression syntax. Hidden operations are
restricted to implicit record dereference and immutable borrowing.
All other operations contribute their Zig operator or call syntax. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
open Tokens

namespace Syntax

def ptr (x : Tokens) := node "ptr_type_aligned" ("*" :: x)
def sliceTy (ro : Bool) (x : Tokens) := node "ptr_type_aligned"
  (["[","]"] ++ (if ro then ["const"] else []) ++ x)
def deref (x : Tokens) := node "deref" (x ++ [".*"])
def call0 (f : Tokens) := Scalar.callOne f []
def call1 (f x : Tokens) := Scalar.callOne f x
def call2 (f x y : Tokens) := call f (comma x y)
def call3 (f x y z : Tokens) := call f (comma x (comma y z))
def call4 (f x y z u : Tokens) := call f (comma x (comma y (comma z u)))
def op (name : String) := field (ident "R") name
def layout (name : String) := field (ident "layout") name
def mem (name : String) := field (field (ident "std") "mem") name
def scalar := ident "K"
def natural := ident "usize"
def matTy (r : Receiver) := ident (if r = .matrix then "Self" else "M")
def openSlice (x i : Tokens) := node "slice_open" (x ++ ["["] ++ i ++ ["..","]"])
def member (name : String) (ty : Tokens) := node "container_field_init" ([name,":"] ++ ty)
def record (xs : List (String × Tokens)) :=
  node "struct_init_dot" ([".","{"] ++
    ((xs.map fun x => [".",x.1,"="] ++ x.2).intersperse [","]).flatten ++ ["}"])
def importFile (name : String) := builtin "@import" (Family.Syntax.stringLit name)
def algebra := decl "alg" false [] (importFile "algebra.zig")
def layoutImport := decl "layout" false [] (importFile "layout.zig")
def matrixImport := decl "Matrix" false [] (field (importFile "matrix.zig") "Matrix")
def allocator := decl "Allocator" false [] (mem "Allocator")

end Syntax
open Syntax

def Kind.tokens (q : Receiver) : Kind → Tokens
  | .unit => ident "void"
  | .word => natural
  | .boolean => ident "bool"
  | .item => scalar
  | .address => ptr scalar
  | .position => ptr natural
  | .allocator => ident "Allocator"
  | .mat => matTy q
  | .matRef => ptr (matTy q)
  | .tensor => ident "Self"
  | .tensorRef => ptr (ident "Self")
  | .view => sliceTy false scalar
  | .values => sliceTy true scalar
  | .words => sliceTy false natural
  | .indices => sliceTy true natural
  | .flags => sliceTy false (ident "bool")
  | .maps => sliceTy true (matTy q)

def Unary.tokens (x : Tokens) : {a b : Kind} → Unary a b → Tokens
  | _, _, .not => Family.Syntax.not x
  | _, _, .count => builtin "@intFromBool" x
  | _, _, .deref | _, _, .unbox => Syntax.deref x
  | _, _, .mat | _, _, .tensor | _, _, .readonly | _, _, .frozen => x
  | _, _, .allocator | _, _, .tAllocator => field x "allocator"
  | _, _, .rows => field x "rows"
  | _, _, .cols => field x "cols"
  | _, _, .data | _, _, .tData => field x "data"
  | _, _, .dims => field x "dims"
  | _, _, .len | _, _, .countIndices | _, _, .countValues | _, _, .countWords
  | _, _, .countMaps => field x "len"
  | _, _, .size => checked (call1 (layout "size") x)
  | _, _, .conj => call1 (op "conj") x
  | _, _, .group => Family.Syntax.group x

def Binary.tokens (x y : Tokens) : {a b c : Kind} → Binary a b c → Tokens
  | _, _, _, .cmp c => Tokens.binary c.tokens x y
  | _, _, _, .bin b => Tokens.binary b.tokens x y
  | _, _, _, .checked b => Tokens.checked (call3 (Family.Syntax.math b.name) natural x y)
  | _, _, _, .drop | _, _, _, .dropIndices => openSlice x y
  | _, _, _, .index | _, _, _, .word | _, _, _, .slot | _, _, _, .flag => Tokens.index x y
  | _, _, _, .row => call1 (field x "row") y
  | _, _, _, .eql => call2 (op "eql") x y
  | _, _, _, .arithmetic a => Tokens.checked (call2 (op a.name) x y)
  | _, _, _, .div => Tokens.checked (call2 (op "div") x y)
  | _, _, _, .pow => Tokens.checked (call2 (op "pow") x y)
  | _, _, _, .same => call3 (mem "eql") natural x y
  | _, _, _, .sameShape => call1 (field x "sameShape") y
  | _, _, _, .encode => Tokens.checked (call2 (layout "encode") x y)
  | _, _, _, .permutation => Tokens.checked (call2 (layout "permutation") x y)

def Term.tokens : {a : Kind} → Term Γ a → Tokens
  | _, .read i => ident i.name
  | _, .nat n => num n
  | _, .bool b => ident (if b then "true" else "false")
  | _, .zero => op "zero"
  | _, .one => op "one"
  | _, .unary op x => op.tokens x.tokens
  | _, .binary op x y => op.tokens x.tokens y.tokens
  | _, .either x y => Family.Syntax.boolOr x.tokens y.tokens
  | _, .branch c x y => Family.Syntax.alt c.tokens x.tokens y.tokens
  | _, .slice v i j => node "slice"
    (v.tokens ++ ["["] ++ i.tokens ++ [".."] ++ j.tokens ++ ["]"])
  | _, .get d i j => call2 (field d.tokens "get") i.tokens j.tokens
  | _, .matrix a m n v => record
    [("allocator",a.tokens),("rows",m.tokens),("cols",n.tokens),("data",v.tokens)]
  | _, .tensor a d v => record [("allocator",a.tokens),("dims",d.tokens),("data",v.tokens)]

end AtgCheck.Zig.Dense
