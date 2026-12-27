import AtgCheck.ZigScalarRules

/-! The generic exact arithmetic fragment. A type factory supplies
compile-time facts about K, a dictionary of its public operations,
and local links. Integer specializations use checked signed bounds.
Record specializations call the selected record's own methods. -/
namespace AtgCheck.Zig.Family

structure API (K : Type) where
  zero : K
  one : K
  fromInt : ℤ → Result K := fun _ => .error (.trap .badControl)
  eql : K → K → Result Bool := fun _ _ => .error (.trap .badControl)
  check : K → Result K := fun _ => .error (.trap .badControl)
  add : K → K → Result K := fun _ _ => .error (.trap .badControl)
  sub : K → K → Result K := fun _ _ => .error (.trap .badControl)
  mul : K → K → Result K := fun _ _ => .error (.trap .badControl)
  neg : K → Result K := fun _ => .error (.trap .badControl)
  div : K → K → Result K := fun _ _ => .error (.trap .badControl)
  pow : K → ℕ → Result K := fun _ _ => .error (.trap .badControl)
  conj : K → Result K := fun _ => .error (.trap .badControl)

inductive Profile
  | signed (bits : ℕ)
  | dyadic
  | record (hasConjugate : Bool)
  deriving DecidableEq, Repr

def Profile.integer : Profile → Bool
  | .signed _ => true
  | _ => false

def Profile.bits : Profile → ℕ
  | .signed w => w
  | _ => 0

def Profile.hasConj : Profile → Bool
  | .record b => b
  | _ => false

structure Frame (K : Type) where
  profile : Profile
  supplied : API K
  embed : ℤ → K := fun _ => supplied.zero
  project : K → ℤ := fun _ => 0
  init : ℤ → ℤ → Result K := fun _ _ => .error (.trap .badControl)
  eql : K → K → Result Bool := fun _ _ => .error (.trap .badControl)
  mul : K → K → Result K := fun _ _ => .error (.trap .badControl)
  modulus : ℕ := 0
  primeInt : ℤ → Result ℕ := fun _ => .error (.trap .badControl)
  primeMul : ℕ → ℕ → Result ℕ := fun _ _ => .error (.trap .badControl)
  primePow : ℕ → ℕ → Result ℕ := fun _ _ => .error (.trap .badControl)

variable {K : Type}

def Frame.zero (f : Frame K) : K :=
  if f.profile.integer then f.embed 0 else f.supplied.zero

def Frame.one (f : Frame K) : K :=
  if f.profile.integer then f.embed 1 else f.supplied.one

def Frame.min (f : Frame K) : ℤ := -(2^(f.profile.bits-1):ℤ)

def Frame.checked (f : Frame K) (n : ℤ) (stop : Stop := .err .overflow) : Result K :=
  if f.min ≤ n ∧ n < -f.min then .ok (f.embed n) else .error stop

inductive TypeTag
  | boolean
  | nat (w : Width)
  | integer
  | data
  | field
  deriving DecidableEq, Repr

@[reducible] def Value (K : Type) : TypeTag → Type
  | .boolean => Bool
  | .nat _ => ℕ
  | .integer => ℤ
  | .data => K
  | .field => ℕ

abbrev Env := List (String × TypeTag)

@[reducible] def Stack (K : Type) : Env → Type
  | [] => Unit
  | (_,t)::Γ => Value K t × Stack K Γ

inductive Slot : Env → TypeTag → Type
  | here {n t Γ} : Slot ((n,t)::Γ) t
  | next {n t u Γ} : Slot Γ t → Slot ((n,u)::Γ) t

variable {Γ : Env} {a b c r : TypeTag} {w u : Width}

def Slot.name : {Γ : Env} → Slot Γ a → String
  | (n,_)::_, .here => n
  | _, .next i => i.name

def Slot.get : {Γ : Env} → Slot Γ a → Stack K Γ → Value K a
  | _, .here, s => s.1
  | _, .next i, s => i.get s.2

def Slot.put : {Γ : Env} → Slot Γ a → Stack K Γ → Value K a → Stack K Γ
  | _, .here, s, v => (v,s.2)
  | _, .next i, s, v => (s.1,i.put s.2 v)

theorem Slot.get_put (i : Slot Γ a) (s : Stack K Γ) (v : Value K a) :
    i.get (i.put s v) = v := by
  induction i with
  | here => rfl
  | next i ih => exact ih s.2 v

inductive Arithmetic
  | add | sub | mul
  deriving DecidableEq, Repr

def Arithmetic.eval (x y : ℤ) : Arithmetic → ℤ
  | .add => x+y
  | .sub => x-y
  | .mul => x*y

def Arithmetic.call (f : API K) : Arithmetic → K → K → Result K
  | .add => f.add
  | .sub => f.sub
  | .mul => f.mul

inductive Flag
  | integer | float | complex | signed | dyadic | hasConjugate
  deriving DecidableEq, Repr

def Flag.eval (profile : Profile) : Flag → Bool
  | .integer | .signed => profile.integer
  | .float | .complex => false
  | .dyadic => decide (profile = .dyadic)
  | .hasConjugate => profile.hasConj

end AtgCheck.Zig.Family
