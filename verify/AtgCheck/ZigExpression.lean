import AtgCheck.ZigMachine

/-! Expressions for the unsigned and slice fragment. The only
nonlocal operations are three statically named calls and one void
call. Later linking theorems instantiate each with its own execution. -/
namespace AtgCheck.Zig
variable {Γ : Ctx} {t r : Ty} {w : Width}

structure Imports where
  contains : List ℕ → ℕ → Result Bool := fun _ _ => .error (.trap .badControl)
  binomial : ℕ → ℕ → Result ℕ := fun _ _ => .error (.trap .badControl)
  gcd : ℕ → ℕ → Result ℕ := fun _ _ => .error (.trap .badControl)
  checkSet : ℕ → List ℕ → Result Unit := fun _ _ => .error (.trap .badControl)

inductive Cmp
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

def Cmp.eval {α : Type} [LinearOrder α] (op : Cmp) (a b : α) : Bool :=
  match op with
  | .eq => decide (a = b)
  | .ne => decide (a ≠ b)
  | .lt => decide (a < b)
  | .le => decide (a ≤ b)
  | .gt => decide (a > b)
  | .ge => decide (a ≥ b)

inductive Bin
  | add | sub | mul | div | mod | bitXor | bitAnd | bitOr
  deriving DecidableEq, Repr

def Bin.eval (p : ℕ) (w : Width) (op : Bin) (a b : ℕ) : Result ℕ :=
  match op with
  | .add => check p w (a+b)
  | .mul => check p w (a*b)
  | .sub => if b ≤ a then .ok (a-b) else .error (.trap .overflow)
  | .div => if b = 0 then .error (.trap .divisionByZero) else .ok (a/b)
  | .mod => if b = 0 then .error (.trap .divisionByZero) else .ok (a%b)
  | .bitXor => .ok (a ^^^ b)
  | .bitAnd => .ok (a &&& b)
  | .bitOr => .ok (a ||| b)

inductive Checked
  | add | mul
  deriving DecidableEq, Repr

def Checked.eval (p : ℕ) (op : Checked) (a b : ℕ) : Result ℕ :=
  check p .ptr (match op with | .add => a+b | .mul => a*b) (.err .overflow)

inductive Expr (Γ : Ctx) : Ty → Type
  | var {t : Ty} (i : Ref Γ t) : Expr Γ t
  | lit {w : Width} (n : ℕ) : Expr Γ (.u w)
  | int {w : Width} (n : ℕ) : Expr Γ (.i w)
  | neg {w : Width} (x : Expr Γ (.i w)) : Expr Γ (.i w)
  | boolean (b : Bool) : Expr Γ .boolean
  | len (x : Expr Γ .view) : Expr Γ .word
  | capacity (x : Expr Γ .buffer) : Expr Γ .word
  | index (x : Expr Γ .view) (i : Expr Γ .word) : Expr Γ .word
  | slot (x : Expr Γ .buffer) (i : Expr Γ .word) : Expr Γ .word
  | flag (x : Expr Γ .flags) (i : Expr Γ .word) : Expr Γ .boolean
  | slice (x : Expr Γ .view) (i j : Expr Γ .word) : Expr Γ .view
  | cmp {w : Width} (op : Cmp) (x y : Expr Γ (.u w)) : Expr Γ .boolean
  | bin {w : Width} (op : Bin) (x y : Expr Γ (.u w)) : Expr Γ (.u w)
  | checked (op : Checked) (x y : Expr Γ .word) : Expr Γ .word
  | trunc {s w : Width} (x : Expr Γ (.u s)) : Expr Γ (.u w)
  | asType {w : Width} (x : Expr Γ (.u w)) : Expr Γ (.u w)
  | widen (explicit : Bool) (x : Expr Γ .word) : Expr Γ (.u .w128)
  | narrow (x : Expr Γ (.u .w128)) : Expr Γ .word
  | divExact {w : Width} (x y : Expr Γ (.u w)) : Expr Γ (.u w)
  | min {w : Width} (x y : Expr Γ (.u w)) : Expr Γ (.u w)
  | parens {t : Ty} (x : Expr Γ t) : Expr Γ t
  | not (x : Expr Γ .boolean) : Expr Γ .boolean
  | and (x y : Expr Γ .boolean) : Expr Γ .boolean
  | or (x y : Expr Γ .boolean) : Expr Γ .boolean
  | ite {t : Ty} (c : Expr Γ .boolean) (x y : Expr Γ t) : Expr Γ t
  | indexFound (x : Expr Γ .view) (i : Expr Γ .word) : Expr Γ .boolean
  | contains (x : Expr Γ .view) (i : Expr Γ .word) : Expr Γ .boolean
  | binomial (n k : Expr Γ .word) : Expr Γ .word
  | gcd (a b : Expr Γ (.u .w256)) : Expr Γ (.u .w256)
  | checkSet (n : Expr Γ .word) (x : Expr Γ .view) : Expr Γ .void

def Expr.eval (p : ℕ) (f : Imports) (σ : Store Γ) : {t : Ty} → Expr Γ t → Result (Val t)
  | _, .var i => .ok (i.read σ)
  | _, .lit (w := w) n => check p w n
  | _, .int (w := w) n => signed p w (n : ℤ)
  | _, .neg (w := w) x => do signed p w (-(← x.eval p f σ))
  | _, .boolean b => .ok b
  | _, .len x => do return (← x.eval p f σ).length
  | _, .capacity x => do return (← x.eval p f σ).length
  | _, .index x i => do get (← x.eval p f σ) (← i.eval p f σ)
  | _, .slot x i => do load (← x.eval p f σ) (← i.eval p f σ)
  | _, .flag x i => do load (← x.eval p f σ) (← i.eval p f σ)
  | _, .slice x i j => do
    let a ← x.eval p f σ
    let b ← i.eval p f σ
    let c ← j.eval p f σ
    if b ≤ c ∧ c ≤ a.length then return (a.take c).drop b
    else .error (.trap .outOfBounds)
  | _, .cmp op x y => do return op.eval (← x.eval p f σ) (← y.eval p f σ)
  | _, .bin (w := w) op x y => do op.eval p w (← x.eval p f σ) (← y.eval p f σ)
  | _, .checked op x y => do op.eval p (← x.eval p f σ) (← y.eval p f σ)
  | _, .trunc (w := w) x => do return (← x.eval p f σ) % w.limit p
  | _, .asType x => x.eval p f σ
  | _, .widen _ x => do check p .w128 (← x.eval p f σ)
  | _, .narrow x => do check p .ptr (← x.eval p f σ) (.err .overflow)
  | _, .divExact x y => do
    let a ← x.eval p f σ
    let b ← y.eval p f σ
    if b = 0 then .error (.trap .divisionByZero)
    else if a % b = 0 then return a / b
    else .error (.trap .nonExactDivision)
  | _, .min x y => do return Min.min (← x.eval p f σ) (← y.eval p f σ)
  | _, .parens x => x.eval p f σ
  | _, .not x => do return !(← x.eval p f σ)
  | _, .and x y => do
    if ← x.eval p f σ then y.eval p f σ else return false
  | _, .or x y => do
    if ← x.eval p f σ then return true else y.eval p f σ
  | _, .ite c x y => do
    if ← c.eval p f σ then x.eval p f σ else y.eval p f σ
  | _, .indexFound x i => do return (← x.eval p f σ).contains (← i.eval p f σ)
  | _, .contains x i => do f.contains (← x.eval p f σ) (← i.eval p f σ)
  | _, .binomial n k => do f.binomial (← n.eval p f σ) (← k.eval p f σ)
  | _, .gcd a b => do f.gcd (← a.eval p f σ) (← b.eval p f σ)
  | _, .checkSet n x => do f.checkSet (← n.eval p f σ) (← x.eval p f σ)

end AtgCheck.Zig
