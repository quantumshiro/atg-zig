import AtgCheck.ZigDenseTrack

/-! The dense statement machine. Local variables disappear at scope
exit. Changes to the pointed-to storage survive. Cleanup runs in
reverse lexical order, including when an ordinary error is returned.
An errdefer runs only for such an error. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}

namespace Control
variable {S T U : Type}

def push (v : T) (body : Action ((T × S) × Heap K) A) : Action (S × Heap K) A :=
  fun z =>
    let y := body ((v,z.1),z.2)
    ((y.1.1.2,y.1.2),y.2)

def accept (s : S) (x : Outcome K A) (k : A → Action (S × Heap K) B) : Run (S × Heap K) B :=
  match x.2 with
  | .ok v => k v (s,x.1)
  | .error e => ((s,x.1),.halt e)

def shouldClean (onlyError : Bool) : Flow A → Bool
  | .halt (.err _) => true
  | .halt _ => false
  | _ => !onlyError

def cleanup (onlyError : Bool) (release : S → Effect K Unit)
    (x : Run (S × Heap K) A) : Run (S × Heap K) A :=
  if shouldClean onlyError x.2 then
    let released := release x.1.1 x.1.2
    accept x.1.1 released (fun _ y => (y,x.2))
  else x

theorem accept_ok (s : S) (h : Heap K) (v : A) (k : A → Action (S × Heap K) B) :
    accept s (h,.ok v) k = k v (s,h) := rfl

theorem accept_err (s : S) (h : Heap K) (e : Stop) (k : A → Action (S × Heap K) B) :
    accept s (h,.error e) k = ((s,h),.halt e) := rfl

theorem push_eq (v : T) (s : S) (h : Heap K) (body : Action ((T × S) × Heap K) A)
    {v' : T} {s' : S} {h' : Heap K} {q : Flow A} (hx : body ((v,s),h) = (((v',s'),h'),q)) :
    push v body (s,h) = ((s',h'),q) := by
  simp only [push,hx]

theorem cleanup_err (onlyError : Bool) (release : S → Effect K Unit) (e : Fault)
    {s : S} (hr : release s h = (h',.ok ())) :
    cleanup (A := A) onlyError release ((s,h),.halt (.err e)) =
      ((s,h'),.halt (.err e)) := by
  simp only [cleanup,shouldClean,if_true,hr,accept_ok]

theorem cleanup_ok (release : S → Effect K Unit) (v : A) {s : S}
    (hr : release s h = (h',.ok ())) :
    cleanup false release ((s,h),.yield v) = ((s,h'),.yield v) := by
  simp only [cleanup,shouldClean,Bool.not_false,if_true,hr,accept_ok]

theorem cleanup_skip (release : S → Effect K Unit) (v : A) (z : S × Heap K) :
    cleanup true release (z,.yield v) = (z,.yield v) := rfl

end Control

inductive Code (r : Kind) : Env → Type
  | done {Γ : Env} : Code r Γ
  | again {Γ : Env} : Code r Γ
  | leave {Γ : Env} : Code r Γ
  | ret {Γ : Env} (v : Term Γ r) : Code r Γ
  | tail {Γ : Env} (call : Call Γ r) : Code r Γ
  | err {Γ : Env} (e : Fault) : Code r Γ
  | decl {Γ : Env} {a : Kind} (n : String) (mutableVar annot : Bool) (v : Term Γ a)
      (k : Code r ((n,a)::Γ)) : Code r Γ
  | bind {Γ : Env} {a : Kind} (n : String) (mutableVar : Bool) (x : Call Γ a)
      (k : Code r ((n,a)::Γ)) : Code r Γ
  | assign {Γ : Env} {a : Kind} (i : Slot Γ a) (v : Term Γ a) (k : Code r Γ) : Code r Γ
  | update {Γ : Env} (op : Bin) (i : Slot Γ .word) (v : Term Γ .word) (k : Code r Γ) : Code r Γ
  | poisonM {Γ : Env} (i : Slot Γ .matRef) (k : Code r Γ) : Code r Γ
  | poisonT {Γ : Env} (i : Slot Γ .tensorRef) (k : Code r Γ) : Code r Γ
  | write {Γ : Env} (act : Write Γ) (k : Code r Γ) : Code r Γ
  | cleanup {Γ : Env} (onlyError : Bool) (act : Write Γ) (k : Code r Γ) : Code r Γ
  | guard {Γ : Env} (block : Bool) (cond : Term Γ .boolean) (body k : Code r Γ) : Code r Γ
  | branch {Γ : Env} (cond : Term Γ .boolean) (yes no k : Code r Γ) : Code r Γ
  | loop {Γ : Env} (cond : Term Γ .boolean) (body k : Code r Γ) : Code r Γ
  | each {Γ : Env} {a : Kind} (block : Bool) (x : String) (xs : Source Γ a)
      (body : Code r ((x,a)::Γ)) (k : Code r Γ) : Code r Γ
  | zip {Γ : Env} {a b : Kind} (block : Bool) (x y : String) (xs : Source Γ a)
      (ys : Source Γ b) (body : Code r ((x,a)::(y,b)::Γ)) (k : Code r Γ) : Code r Γ
  | triple {Γ : Env} {a b c : Kind} (block : Bool) (x y z : String)
      (xs : Source Γ a) (ys : Source Γ b) (zs : Source Γ c)
      (body : Code r ((x,a)::(y,b)::(z,c)::Γ)) (k : Code r Γ) : Code r Γ

end AtgCheck.Zig.Dense
