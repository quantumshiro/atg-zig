import AtgCheck.ZigGenericKernel

/-! Universal specialization equations for the exact Ops wrappers.
The discarded floating-point branches cannot be reached. Custom
records use the supplied record operations and signed integers use
the standard-library checked operations. -/
set_option maxRecDepth 4096
namespace AtgCheck.Zig.Family.Ops
variable {K R : Type} {p fuel : ℕ} {f : Frame K}

def FromIntCorrect (proc : Method X .data) : Prop :=
  ∀ {K : Type} (p fuel : ℕ) (f : Frame K) (x : ℤ),
    proc.run p fuel f (x,()) =
      if f.profile.integer then f.checked x
      else if f.profile = .dyadic then f.init x 0 else f.supplied.fromInt x

theorem fromInt_correct : FromIntCorrect fromInt := by
  intro K p fuel f x
  simp [fromInt,Method.run,Code.result_guard_return,Code.result_ret,Term.eval,Flag.eval,
    Slot.get,Unary.eval,ok_bind]

def EqlCorrect (proc : Method AB .boolean) : Prop :=
  ∀ {K : Type} (p fuel : ℕ) (f : Frame K) (a b : K),
    proc.run p fuel f (a,b,()) =
      if f.profile.integer then .ok (decide (f.project a = f.project b)) else f.supplied.eql a b

theorem eql_correct : EqlCorrect eql := by
  intro K p fuel f a b
  by_cases h : f.profile.integer = true <;>
    simp [eql,Method.run,Code.result_guard_return,Code.result_ret,Term.eval,Flag.eval,
      Slot.get,Binary.eval,Cmp.eval,ok_bind,h]

def CheckCorrect (proc : Method V .data) : Prop :=
  ∀ {K : Type} (p fuel : ℕ) (f : Frame K) (x : K), proc.run p fuel f (x,()) = .ok x

theorem check_correct : CheckCorrect check := by
  intro K p fuel f x
  rfl

def BinaryCorrect (op : Arithmetic) (proc : Method AB .data) : Prop :=
  ∀ {K : Type} (p fuel : ℕ) (f : Frame K) (a b : K),
    proc.run p fuel f (a,b,()) =
      if f.profile.integer then f.checked (op.eval (f.project a) (f.project b))
      else op.call f.supplied a b

def AddCorrect := BinaryCorrect .add
def SubCorrect := BinaryCorrect .sub
def MulCorrect := BinaryCorrect .mul

theorem binary_correct (op : Arithmetic) : BinaryCorrect op (binary op) := by
  intro K p fuel f a b
  simp [binary,Method.run,Code.result_guard_return,Code.result_ret,Term.eval,Flag.eval,
    Slot.get,Binary.eval,ok_bind]

theorem add_correct : AddCorrect add := binary_correct _
theorem sub_correct : SubCorrect sub := binary_correct _
theorem mul_correct : MulCorrect mul := binary_correct _

def NegCorrect (proc : Method A .data) : Prop :=
  ∀ {K : Type} (p fuel : ℕ) (f : Frame K) (a : K),
    proc.run p fuel f (a,()) =
      if f.profile.integer then f.checked (-f.project a) else f.supplied.neg a

theorem neg_correct : NegCorrect neg := by
  intro K p fuel f a
  simp [neg,Method.run,Code.result_guard_return,Code.result_ret,Term.eval,Flag.eval,
    Slot.get,Unary.eval,ok_bind]

def ConjCorrect (proc : Method V .data) : Prop :=
  ∀ {K : Type} (p fuel : ℕ) (f : Frame K) (a : K),
    proc.run p fuel f (a,()) =
      if f.profile.hasConj then f.supplied.conj a else .ok a

theorem conj_correct : ConjCorrect conj := by
  intro K p fuel f a
  cases h : f.profile <;>
    simp [conj,Method.run,Code.result_guard_return,Code.result_ret,Term.eval,Flag.eval,Slot.get,
      Unary.eval,ok_bind,h,Profile.integer,Profile.hasConj]
  rfl

def link (p fuel : ℕ) (f : Frame K) : Frame K :=
  { f with eql := fun x y => eql.run p fuel f (x,y,())
           mul := fun x y => mul.run p fuel f (x,y,()) }

def methods (p fuel : ℕ) (f : Frame K) : API K where
  zero := f.zero
  one := f.one
  fromInt x := fromInt.run p fuel f (x,())
  eql x y := eql.run p fuel f (x,y,())
  check x := check.run p fuel f (x,())
  add x y := add.run p fuel f (x,y,())
  sub x y := sub.run p fuel f (x,y,())
  mul x y := mul.run p fuel f (x,y,())
  neg x := neg.run p fuel f (x,())
  div x y := div.run p fuel (link p fuel f) (x,y,())
  pow x n := pow.run p fuel (link p fuel f) (x,n,())
  conj x := conj.run p fuel f (x,())

end AtgCheck.Zig.Family.Ops
