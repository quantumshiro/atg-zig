import AtgCheck.ZigExpression

/-! Structured control flow. Early returns, errors and traps preserve
the writes already performed. While loops take a budget for the number
of times the body may execute. Termination proofs quantify over every
sufficient budget. Finite ranges and slice iteration need no budget. -/
namespace AtgCheck.Zig

inductive Flow (α : Type)
  | next
  | yield (x : α)
  | leave
  | again
  | halt (s : Stop)
  deriving DecidableEq, Repr

abbrev Run (S α : Type) := S × Flow α
abbrev Action (S α : Type) := S → Run S α

namespace Run
variable {S T α β : Type}

def pure (s : S) : Run S α := (s,.next)

def bind (x : Run S α) (k : Action S α) : Run S α :=
  match x.2 with
  | .next => k x.1
  | _ => x

def expect (s : S) (x : Result β) (k : β → Run S α) : Run S α :=
  match x with
  | .error e => (s,.halt e)
  | .ok a => k a

def pop (x : Run (T × S) α) : Run S α := (x.1.2,x.2)

def enter (s : S) (b : T) (k : Action (T × S) α) : Run S α := pop (k (b,s))

def step (x : Run S α) (k : Action S α) : Run S α :=
  match x.2 with
  | .next | .again => k x.1
  | .leave => pure x.1
  | _ => x

def each (body : Action (T × S) α) : List T → Action S α
  | [], s => pure s
  | a::as, s => step (enter s a body) (each body as)

def zip (body : Action (T × β × S) α) : List T → List β → Action S α
  | [], [], s => pure s
  | a::as, b::bs, s => step (pop (pop (body (a,b,s)))) (zip body as bs)
  | _, _, s => (s,.halt (.trap .lengthMismatch))

def indexed (body : Action (T × ℕ × S) α) : List T → ℕ → Action S α
  | [], _, s => pure s
  | a::as, j, s => step (pop (pop (body (a,j,s)))) (indexed body as (j+1))

def repeatWhile (cond : S → Result Bool) (body inc : Action S α) :
    ℕ → Action S α
  | 0, s => expect s (cond s) fun b => if b then (s,.halt .timeout) else pure s
  | n+1, s => expect s (cond s) fun b =>
      if b then step (body s) (fun y => bind (inc y) (repeatWhile cond body inc n)) else pure s

@[simp] theorem bind_next (s : S) (k : Action S α) :
    bind (pure s) k = k s := rfl

@[simp] theorem bind_halt (s : S) (e : Stop) (k : Action S α) :
    bind (s,.halt e) k = (s,.halt e) := rfl

@[simp] theorem bind_yield (s : S) (x : α) (k : Action S α) :
    bind (s,.yield x) k = (s,.yield x) := rfl

@[simp] theorem step_next (s : S) (k : Action S α) :
    step (pure s) k = k s := rfl

@[simp] theorem step_halt (s : S) (e : Stop) (k : Action S α) :
    step (s,.halt e) k = (s,.halt e) := rfl

@[simp] theorem step_yield (s : S) (x : α) (k : Action S α) :
    step (s,.yield x) k = (s,.yield x) := rfl

@[simp] theorem expect_ok (s : S) (x : β) (k : β → Run S α) : expect s (.ok x) k = k x := rfl
@[simp] theorem expect_error (s : S) (e : Stop) (k : β → Run S α) :
    expect s (.error e) k = (s,.halt e) := rfl

theorem repeatWhile_true (cond : S → Result Bool) (body inc : Action S α)
    {s : S} (yes : cond s = .ok true) (n : ℕ) :
    repeatWhile cond body inc (n+1) s =
      step (body s) (fun y => bind (inc y) (repeatWhile cond body inc n)) := by
  rw [repeatWhile,yes]
  rfl

theorem repeatWhile_false (cond : S → Result Bool) (body inc : Action S α)
    {s : S} (no : cond s = .ok false) (n : ℕ) :
    repeatWhile cond body inc n s = pure s := by
  cases n <;> rw [repeatWhile,no] <;> rfl

end Run
end AtgCheck.Zig
