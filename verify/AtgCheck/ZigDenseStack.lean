import AtgCheck.ZigDenseWords

/-! Dense-program variables and links. A pointer capture is an
allocation and index, distinct from a copied value. Record arguments
contain descriptors. Pointer receivers use an option so that the
final assignment of undefined in deinit has a visible effect. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}

inductive Kind
  | unit | boolean | word | item | allocator
  | address | position
  | mat | matRef | tensor | tensorRef
  | view | values | indices | words | flags | maps
  deriving DecidableEq, Repr

@[reducible] def Value (K : Type) : Kind → Type
  | .unit => Unit
  | .boolean => Bool
  | .word | .allocator => ℕ
  | .item => K
  | .address | .position => Address
  | .mat => Mat
  | .matRef => Option Mat
  | .tensor => Tensor
  | .tensorRef => Option Tensor
  | .view | .values | .indices | .words | .flags => Span
  | .maps => List Mat

abbrev Env := List (String × Kind)

@[reducible] def Stack (K : Type) : Env → Type
  | [] => Unit
  | (_,t)::Γ => Value K t × Stack K Γ

inductive Slot : Env → Kind → Type
  | here {n t Γ} : Slot ((n,t)::Γ) t
  | next {n t u Γ} : Slot Γ t → Slot ((n,u)::Γ) t

variable {Γ : Env} {a b c r : Kind}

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

abbrev State (K : Type) (Γ : Env) := Stack K Γ × Heap K

def refused {A : Type} : Result A := .error (.trap .badControl)
def unsupported {K A : Type} : Effect K A := fun h => (h,refused)

structure Links (K : Type) where
  ops : Family.API K
  row : Heap K → Mat → ℕ → Result Span := fun _ _ _ => refused
  get : Heap K → Mat → ℕ → ℕ → Result K := fun _ _ _ _ => refused
  set : Mat → ℕ → ℕ → K → Effect K Unit := fun _ _ _ _ => unsupported
  init : ℕ → ℕ → ℕ → Effect K Mat := fun _ _ _ => unsupported
  fromSlice : ℕ → ℕ → ℕ → Span → Effect K Mat := fun _ _ _ _ => unsupported
  clone : Mat → ℕ → Effect K Mat := fun _ _ => unsupported
  deinit : Mat → Effect K Unit := fun _ => unsupported
  identity : ℕ → ℕ → Effect K Mat := fun _ _ => unsupported
  transpose : Mat → ℕ → Effect K Mat := fun _ _ => unsupported
  submatrix : Mat → ℕ → Span → Span → Effect K Mat := fun _ _ _ _ => unsupported
  swapRows : Mat → ℕ → ℕ → Effect K Unit := fun _ _ _ => unsupported
  size : List ℕ → Result ℕ := fun _ => refused
  encode : List ℕ → List ℕ → Result ℕ := fun _ _ => refused
  sameShape : Heap K → Tensor → Tensor → Result Bool := fun _ _ _ => refused
  tInit : ℕ → Span → Effect K Tensor := fun _ _ => unsupported
  tFromSlice : ℕ → Span → Span → Effect K Tensor := fun _ _ _ => unsupported
  tClone : Tensor → ℕ → Effect K Tensor := fun _ _ => unsupported
  tDeinit : Tensor → Effect K Unit := fun _ => unsupported
  tSet : Tensor → Span → K → Effect K Unit := fun _ _ _ => unsupported
  combine : Tensor → ℕ → Tensor → Bool → Effect K Tensor := fun _ _ _ _ => unsupported
  decode : Span → ℕ → Span → Effect K Unit := fun _ _ _ => unsupported
  mask : ℕ → ℕ → Span → Effect K Span := fun _ _ _ => unsupported
  permutation : Heap K → ℕ → Span → Result Unit := fun _ _ _ => refused
  groupedShape : ℕ → Span → Span → ℕ → Effect K Span := fun _ _ _ _ => unsupported
  group : Tensor → ℕ → Span → ℕ → Effect K Tensor := fun _ _ _ _ => unsupported
  product : Tensor → ℕ → Tensor → Effect K Tensor := fun _ _ _ => unsupported
  applyMap : Tensor → ℕ → ℕ → Mat → Effect K Tensor := fun _ _ _ _ => unsupported

end AtgCheck.Zig.Dense
