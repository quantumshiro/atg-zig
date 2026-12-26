import AtgCheck.ZigScalarOps

/-! A typed source interpreter for scalar methods. Boolean tests
short-circuit, branch evaluation is lazy and a fallible expression
stops its enclosing computation at the first error. -/
namespace AtgCheck.Zig.Scalar
variable {Γ : Ctx} {t : Ty} {w u v : Width} {a b c r : Kind}

inductive Term (Γ : Ctx) : Kind → Type
  | read {t : Ty} (i : Ref Γ t) : Term Γ (.value t)
  | lit {w : Width} (n : ℕ) : Term Γ (I w)
  | nat {w : Width} (n : ℕ) : Term Γ (U w)
  | bool (b : Bool) : Term Γ B
  | null : Term Γ .optional
  | qZero : Term Γ Q
  | dZero : Term Γ D
  | unary {a b : Kind} (op : Unary a b) (x : Term Γ a) : Term Γ b
  | binary {a b c : Kind} (op : Binary a b c) (x : Term Γ a) (y : Term Γ b) : Term Γ c
  | parens {a : Kind} (x : Term Γ a) : Term Γ a
  | and (x y : Term Γ B) : Term Γ B
  | or (x y : Term Γ B) : Term Γ B
  | ite {a : Kind} (cond : Term Γ B) (x y : Term Γ a) : Term Γ a

def Term.eval (p : ℕ) (f : Links) (s : Store Γ) :
    {a : Kind} → Term Γ a → Result (Data a)
  | _, .read i => .ok (i.read s)
  | _, .lit (w := w) n => signed p w (n : ℤ)
  | _, .nat (w := w) n => check p w n
  | _, .bool b => .ok b
  | _, .null => .ok none
  | _, .qZero => f.int 0
  | _, .dZero => .ok (0,0)
  | _, .unary op x => do op.eval p f (← x.eval p f s)
  | _, .binary op x y => do op.eval p f (← x.eval p f s) (← y.eval p f s)
  | _, .parens x => x.eval p f s
  | _, .and x y => do if ← x.eval p f s then y.eval p f s else return false
  | _, .or x y => do if ← x.eval p f s then return true else y.eval p f s
  | _, .ite q x y => do if ← q.eval p f s then x.eval p f s else y.eval p f s

inductive Code (r : Kind) : Ctx → Type
  | done {Γ : Ctx} : Code r Γ
  | ret {Γ : Ctx} (x : Term Γ r) : Code r Γ
  | err {Γ : Ctx} (e : Fault) : Code r Γ
  | decl {Γ : Ctx} {t : Ty} (n : String) (mutable annot : Bool)
      (x : Term Γ (.value t)) (k : Code r ((n,t)::Γ)) : Code r Γ
  | updateI {Γ : Ctx} {w : Width} (i : Ref Γ (.i w)) (op : Integer)
      (x : Term Γ (I w)) (k : Code r Γ) : Code r Γ
  | updateU {Γ : Ctx} {w : Width} (i : Ref Γ (.u w)) (op : Bin)
      (x : Term Γ (U w)) (k : Code r Γ) : Code r Γ
  | guard {Γ : Ctx} (c : Term Γ B) (body k : Code r Γ) : Code r Γ
  | loop {Γ : Ctx} (c : Term Γ B) (inc body k : Code r Γ) : Code r Γ

def Code.exec (p fuel : ℕ) (f : Links) :
    {Γ : Ctx} → Code r Γ → Action (Store Γ) (Data r)
  | _, .done, s => Run.pure s
  | _, .ret x, s => Run.expect s (x.eval p f s) fun v => (s,.yield v)
  | _, .err e, s => (s,.halt (.err e))
  | _, .decl _ _ _ x k, s =>
    Run.expect s (x.eval p f s) fun v => Run.enter s v (k.exec p fuel f)
  | _, .updateI (w := w) i op x k, s => Run.expect s (x.eval p f s) fun v =>
    Run.expect s (op.eval p w (i.read s) v) fun y => k.exec p fuel f (i.set s y)
  | _, .updateU (w := w) i op x k, s => Run.expect s (x.eval p f s) fun v =>
    Run.expect s (op.eval p w (i.read s) v) fun y => k.exec p fuel f (i.set s y)
  | _, .guard c body k, s => Run.expect s (c.eval p f s) fun q =>
    if q then Run.bind (body.exec p fuel f s) (k.exec p fuel f) else k.exec p fuel f s
  | _, .loop c inc body k, s =>
    Run.bind (Run.repeatWhile (fun y => c.eval p f y) (body.exec p fuel f)
      (inc.exec p fuel f) fuel s) (k.exec p fuel f)

structure Method (Γ : Ctx) (r : Kind) where
  name : String
  visible : Bool
  fallible : Bool
  body : Code r Γ

def returned {α : Type} : Flow α → Result α
  | .yield v => .ok v
  | .halt e => .error e
  | .next => .error (.trap .missingReturn)
  | .leave | .again => .error (.trap .badControl)

def Method.run (m : Method Γ r) (p fuel : ℕ) (f : Links) (s : Store Γ) :
    Result (Data r) := returned (m.body.exec p fuel f s).2

theorem direct (p fuel : ℕ) (f : Links) (s : Store Γ) (x : Term Γ r) :
    returned ((Code.ret x).exec p fuel f s).2 = x.eval p f s := by
  rw [Code.exec]
  cases x.eval p f s <;> rfl

end AtgCheck.Zig.Scalar
