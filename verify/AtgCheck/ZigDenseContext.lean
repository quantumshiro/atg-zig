import AtgCheck.ZigDenseAlignment
import AtgCheck.ZigDenseRules

/-! Captured factory context for Matrix and Tensor. The context
records every non-method member of each returned struct, including
the nested declaration syntax. The nested methods have no execution
claim here. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
open Tokens Syntax

scoped notation "d₀" => Term.read Slot.here
scoped notation "d₁" => Term.read (Slot.next Slot.here)
scoped notation "d₂" => Term.read (Slot.next (Slot.next Slot.here))
scoped notation "d₃" => Term.read (Slot.next (Slot.next (Slot.next Slot.here)))
scoped notation "d₄" => Term.read (Slot.next (Slot.next (Slot.next (Slot.next Slot.here))))
scoped notation "d₅" => Term.read (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next Slot.here)))))
scoped notation "d₆" => Term.read (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next Slot.here))))))
scoped notation "d₇" => Term.read (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next Slot.here)))))))
scoped notation "d₈" => Term.read (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next Slot.here))))))))
scoped notation "d₉" => Term.read (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next Slot.here)))))))))
scoped notation "d₁₀" => Term.read (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next Slot.here))))))))))
scoped notation "d₁₁" => Term.read (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next Slot.here)))))))))))
scoped notation "d₁₂" => Term.read (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next Slot.here))))))))))))
scoped notation "d₁₃" => Term.read (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next Slot.here)))))))))))))
scoped notation "d₁₄" => Term.read (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next (Slot.next Slot.here))))))))))))))

def MatrixImports (standard math alg alloc : Tokens) : Prop :=
  standard = stdAlias ∧ math = mathAlias ∧ alg = algebra ∧ alloc = allocator

def TensorImports (standard math alg alloc layout matrix : Tokens) : Prop :=
  MatrixImports standard math alg alloc ∧ layout = layoutImport ∧ matrix = matrixImport

namespace Syntax

def scalarOps := decl "R" false [] (call1 (field (ident "alg") "Ops") scalar)
def selfType := decl "Self" false [] (builtin "@This" [])
def allocatorField := member "allocator" (ident "Allocator")
def dataField := member "data" (sliceTy false scalar)

def nested (xs : List Tokens) (methods : List Tokens := []) :=
  let fields := (xs.intersperse [","]).flatten
  node "container_decl" (["struct","{"] ++ fields ++
    (if methods.isEmpty then [] else ","::methods.flatten) ++ ["}"])

def destructor (name type : String) (first second : Tokens) :=
  node "fn_decl" (node "fn_proto_simple"
    (["pub","fn","deinit","(",name,":"] ++ ptr (ident type) ++ [")"] ++ ident "void") ++
    block [(first,true),(second,true),(poison name,true)])

def release (name : String) :=
  call1 (field (field (ident "p") "allocator") "free") (field (ident "p") name)

def firstIndices (name : String) :=
  node "slice" (field (ident "p") name ++ ["["] ++ num 0 ++ [".."] ++
    field (ident "p") "count" ++ ["]"])

def minor :=
  node "fn_decl" (node "fn_proto_multi"
    (["pub","fn","minor","(","p",":"] ++ ident "PivotIndices" ++ [",","a",":"] ++
      ident "Allocator" ++ [",","m",":"] ++ ident "Self" ++ [")","!"] ++ ident "Self") ++
    block [(Family.Syntax.ret (call3 (field (ident "m") "submatrix")
      (ident "a") (firstIndices "rows") (firstIndices "cols")),true)])

def elimination :=
  decl "Elimination" false [] <| nested
    [member "count" natural,member "last" scalar,member "odd" (ident "bool")]

def pivotIndices :=
  Family.Syntax.publicConst "PivotIndices" [] <| nested
    [allocatorField,member "rows" (sliceTy false natural),member "cols" (sliceTy false natural),
      member "count" natural]
    [destructor "p" "PivotIndices" (release "rows") (release "cols"),minor]

def component (name : String) := call0 (field (field (ident "f") name) "deinit")

def factorization :=
  Family.Syntax.publicConst "Factorization" [] <| nested
    [member "u" (ident "Self"),member "v" (ident "Self")]
    [destructor "f" "Factorization" (component "u") (component "v")]

end Syntax

def Mtx.context : Family.Factory :=
  (Family.Syntax.factory "Matrix" "K" "type",[scalarOps],
    [selfType,allocatorField,member "rows" natural,member "cols" natural,
      dataField,elimination,pivotIndices,factorization])

def Ten.context : Family.Factory :=
  (Family.Syntax.factory "Tensor" "K" "type",
    [scalarOps,decl "M" false [] (call1 (ident "Matrix") scalar)],
    [selfType,Family.Syntax.publicConst "Scalar" [] scalar,allocatorField,
      member "dims" (sliceTy true natural),dataField])

end AtgCheck.Zig.Dense
