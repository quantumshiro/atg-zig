import AtgCheck.ZigDenseControl

/-! Source evaluation for dense methods. The final execution record
includes the argument state and the heap. Ordinary calls project out
the heap and return value. A separate projection exposes updates to
pointer receivers. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}

def Code.exec (p fuel : ℕ) (f : Links K) :
    {Γ : Env} → Code r Γ → Action (State K Γ) (Value K r)
  | _, .done, z => Run.pure z
  | _, .again, z => (z,.again)
  | _, .leave, z => (z,.leave)
  | _, .ret v, z => Run.expect z (v.eval p z.2 f z.1) fun x => (z,.yield x)
  | _, .tail call, z => Control.accept z.1 (call.eval p f z.1 z.2) fun x y => (y,.yield x)
  | _, .err e, z => (z,.halt (.err e))
  | _, .decl _ _ _ v k, z => Run.expect z (v.eval p z.2 f z.1) fun x =>
    Control.push x (k.exec p fuel f) z
  | _, .bind _ _ call k, z => Control.accept z.1 (call.eval p f z.1 z.2) fun x =>
    Control.push x (k.exec p fuel f)
  | _, .assign i v k, z => Run.expect z (v.eval p z.2 f z.1) fun x =>
    k.exec p fuel f (i.put z.1 x,z.2)
  | _, .update op i v k, z => Run.expect z (v.eval p z.2 f z.1) fun x =>
    Run.expect z (op.eval p .ptr (i.get z.1) x) fun n => k.exec p fuel f (i.put z.1 n,z.2)
  | _, .poisonM i k, z => k.exec p fuel f (i.put z.1 none,z.2)
  | _, .poisonT i k, z => k.exec p fuel f (i.put z.1 none,z.2)
  | _, .write act k, z => Control.accept z.1 (act.eval p f z.1 z.2) fun _ => k.exec p fuel f
  | _, .cleanup onlyError act k, z =>
    Control.cleanup onlyError (fun s h => act.eval p f s h) (k.exec p fuel f z)
  | _, .guard _ c body k, z => Run.expect z (c.eval p z.2 f z.1) fun b =>
    if b then Run.bind (body.exec p fuel f z) (k.exec p fuel f) else k.exec p fuel f z
  | _, .branch c yes no k, z => Run.expect z (c.eval p z.2 f z.1) fun b =>
    Run.bind (if b then yes.exec p fuel f z else no.exec p fuel f z) (k.exec p fuel f)
  | _, .loop c body k, z =>
    Run.bind (Run.repeatWhile (fun s => c.eval p s.2 f s.1) (body.exec p fuel f)
      Run.pure fuel z) (k.exec p fuel f)
  | _, .each _ _ xs body k, z =>
    Run.bind (Track.loop (xs.eval p z.2 f z.1)
      (fun x => Control.push x (body.exec p fuel f)) z) (k.exec p fuel f)
  | _, .zip _ _ _ xs ys body k, z =>
    Run.bind (Track.loop (xs.zip p z.2 f z.1 ys)
      (fun t => Control.push t.2 (Control.push t.1 (body.exec p fuel f))) z) (k.exec p fuel f)
  | _, .triple _ _ _ _ xs ys zs body k, z =>
    Run.bind (Track.loop (xs.triple p z.2 f z.1 ys zs)
      (fun t => Control.push t.2.2 (Control.push t.2.1
        (Control.push t.1 (body.exec p fuel f)))) z) (k.exec p fuel f)

def finish (K : Type) : {r : Kind} → Flow (Value K r) → Result (Value K r)
  | _, .yield v => .ok v
  | _, .halt e => .error e
  | .unit, .next => .ok ()
  | _, _ => .error (.trap .missingReturn)

def output (x : Run (State K Γ) (Value K r)) : Outcome K (Value K r) :=
  (x.1.2,finish K x.2)

def Code.run (p fuel : ℕ) (f : Links K) (s : Stack K Γ) (h : Heap K) (c : Code r Γ) :
    Outcome K (Value K r) := output (c.exec p fuel f (s,h))

inductive Receiver
  | matrix | tensor
  deriving DecidableEq, Repr

structure Method (Γ : Env) (r : Kind) where
  receiver : Receiver
  name : String
  exported : Bool
  fallible : Bool
  body : Code r Γ

def Method.run (m : Method Γ r) (p fuel : ℕ) (f : Links K) (s : Stack K Γ) (h : Heap K) :
    Outcome K (Value K r) := m.body.run p fuel f s h

end AtgCheck.Zig.Dense
