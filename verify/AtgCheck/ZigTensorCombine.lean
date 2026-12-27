import AtgCheck.ZigTensorCombineLoop

/-! Shape rejection and both public arithmetic entry points. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}
variable {ds cs es : List ℕ} {x y : K} {g : Heap K}
variable {rep : K → R → Prop} {X Y Z : ℕ → R} {allow : Stop → Prop} {P : Heap K → Tensor → Prop}
variable [Ring R]

def CheckedPair (p : ℕ) (h : Heap K) (owner : ℕ) (ds es : List ℕ)
    (allow : Stop → Prop) (rep : K → R → Prop) (Z : ℕ → R) (y : Outcome K Tensor) :=
  if ds ≠ es then y = (h,.error (.err .invalidShape))
  else Produces p h owner ds allow (Elements rep Z) y

def CombineCorrect (proc : Method Combine .tensor) : Prop :=
  ∀ {K R : Type} [Ring R] p fuel (f : Links K) (h : Heap K) d e ds es owner (minus : Bool)
    (allow : Stop → Prop) (rep : K → R → Prop) (X Y : ℕ → R),
    Family.ExactOps p allow rep f.ops → CheckedErrors allow →
    Tensor.Model p rep h d ds X → Tensor.Model p rep h e es Y →
    CheckedPair p h owner ds es allow rep (combined minus X Y)
      (proc.run p fuel (links p fuel f) (d,owner,e,minus,()) h)

theorem combine_correct : CombineCorrect combine := by
  intro K R inst p fuel f h d e ds es owner minus allow rep X Y law errors hd he
  have src : combine.body =
      Code.guard false (.unary .not (.binary .sameShape d₀ d₂)) (.err .invalidShape)
        (.bind "out" true (.tInit d₁ (.unary .dims d₀)) combineWork) := rfl
  have ne : (Term.unary .not (.binary .sameShape d₀ d₂) : Term Combine _).eval p h
      (links p fuel f) (d,owner,e,minus,()) = .ok (decide (ds ≠ es)) :=
    different fuel f hd.valid he.valid rfl rfl
  rw [Method.run,src,Code.run_guard_error,ne,invoke_ok,CheckedPair]
  by_cases hm : ds ≠ es
  · simp only [decide_eq_true_eq,if_pos hm]
  simp only [decide_eq_true_eq,if_neg hm,Code.run_bind]
  obtain rfl := not_not.mp hm
  change Produces _ _ _ _ _ _ (((links p fuel f).tInit owner d.dims h).seq _)
  rw [allocate fuel f owner hd.valid.shape hd.valid.dims]
  apply launch owner hd.valid.shape hd.valid.dims
  exact fun _ _ ready _ => combine_work fuel law errors hd he minus ready

def withCombine (p fuel : ℕ) (f : Links K) : Links K :=
  { links p fuel f with
    combine := fun d a e b => combine.run p fuel (links p fuel f) (d,a,e,b,()) }

def AddCorrect (proc : Method Args .tensor) : Prop :=
  ∀ {K R : Type} [Ring R] p fuel (f : Links K) (h : Heap K) d e ds es owner
    (allow : Stop → Prop) (rep : K → R → Prop) (X Y : ℕ → R),
    Family.ExactOps p allow rep f.ops → CheckedErrors allow →
    Tensor.Model p rep h d ds X → Tensor.Model p rep h e es Y →
    CheckedPair p h owner ds es allow rep (fun i => X i + Y i)
      (proc.run p fuel (withCombine p fuel f) (d,owner,e,()) h)

theorem add_correct : AddCorrect add := by
  intro K R inst p fuel f h d e ds es owner allow rep X Y law errors hd he
  rw [add,Method.run,Code.run_tail]
  exact combine_correct p fuel f h d e ds es owner false allow rep X Y law errors hd he

def SubCorrect (proc : Method Args .tensor) : Prop :=
  ∀ {K R : Type} [Ring R] p fuel (f : Links K) (h : Heap K) d e ds es owner
    (allow : Stop → Prop) (rep : K → R → Prop) (X Y : ℕ → R),
    Family.ExactOps p allow rep f.ops → CheckedErrors allow →
    Tensor.Model p rep h d ds X → Tensor.Model p rep h e es Y →
    CheckedPair p h owner ds es allow rep (fun i => X i - Y i)
      (proc.run p fuel (withCombine p fuel f) (d,owner,e,()) h)

theorem sub_correct : SubCorrect sub := by
  intro K R inst p fuel f h d e ds es owner allow rep X Y law errors hd he
  rw [sub,Method.run,Code.run_tail]
  exact combine_correct p fuel f h d e ds es owner true allow rep X Y law errors hd he

end Ten
end AtgCheck.Zig.Dense
