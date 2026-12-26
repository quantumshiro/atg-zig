import AtgCheck.ProbeAlgorithm

/-! The one-color finite shortcut. All stages are identity matchings except for the chosen middle stage. It obeys the same wire and probe laws without allocating padded copies. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

namespace Direct
variable {n N r : ℕ} [NeZero N] {τ : Equiv.Perm (Fin n)}

abbrev size (n : ℕ) (_ : Fin N) := n

def apply (τ : Equiv.Perm (Fin n)) (r : ℕ) (j : Fin N) : Equiv.Perm (Fin n) :=
  if r ≤ j.val then τ else Equiv.refl _

def slot (r : ℕ) (τ : Equiv.Perm (Fin n)) (x : Tile n N) : Slot (@size N n) :=
  ⟨x.2,apply τ r x.2 x.1⟩

omit [NeZero N] in
lemma unique : Function.Injective (slot (N:=N) r τ) := by
  rintro ⟨i,j⟩ ⟨x,y⟩ h
  have e : j=y := congrArg Sigma.fst h
  subst y
  have m := congrArg (fun z : Slot (@size N n) => z.2.val) h
  exact Prod.ext ((apply τ r j).injective (Fin.ext m)) rfl

def positions (r : ℕ) (τ : Equiv.Perm (Fin n)) : Positions (Tile n N) (Fin N) (size n) where
  src := slot (r+1) τ
  dst := slot r τ
  src_inj := unique
  dst_inj := unique
  same _ := rfl

def id (x : Port n (@size N n)) : Fin n :=
  match x with
  | .inl i => i
  | .inr u => u.2

def stage (x : Port n (@size N n)) : ℕ :=
  match x with
  | .inl _ => 0
  | .inr u => u.1.val+1

omit [NeZero N] in
lemma port {x y : Port n (@size N n)} (a : id x = id y) (e : stage x = stage y) : x=y := by
  rcases x with i | ⟨i,j⟩ <;> rcases y with u | ⟨u,v⟩ <;>
    simp only [stage,Nat.succ.injEq,Nat.succ_ne_zero,reduceCtorEq] at e <;>
    try contradiction
  · exact congrArg _ a
  · have z := Fin.ext e
    subst u
    exact congrArg (fun w => Sum.inr (Sigma.mk i w)) a

def fixed (n N : ℕ) : Harness n (@size N n) where
  wire x y := id x=id y ∧
    (stage x + 1 = stage y ∨ (stage x=N ∧ stage y=0))
  outgoing := by
    rintro x y z ⟨a,h⟩ ⟨b,g⟩
    have bound : stage y ≤ N := by rcases y with i|⟨i,j⟩ <;> simp only [stage] <;> omega
    have upper : stage z ≤ N := by rcases z with i|⟨i,j⟩ <;> simp only [stage] <;> omega
    exact port (a.symm.trans b) (by omega)
  incoming := by
    rintro x y z ⟨a,h⟩ ⟨b,g⟩
    exact port (a.trans b.symm) (by omega)

theorem supports (h : r < N) (τ : Equiv.Perm (Fin n)) :
    Express (fixed n N) (positions r τ) τ := by
  constructor
  · intro i
    refine ⟨?_,Or.inl rfl⟩
    change i = apply τ (r+1) (0 : Fin N) i
    simp [apply]
  · intro i u v e
    refine ⟨?_,Or.inl (congrArg Nat.succ e)⟩
    change apply τ r u i = apply τ (r+1) v i
    unfold apply
    simp only [← e,Nat.add_le_add_iff_right]
  · intro i j e
    refine ⟨?_,Or.inr ⟨e,rfl⟩⟩
    change apply τ r j i = τ i
    rw [apply,if_pos (show r ≤ j.val by omega)]

end Direct

end AtgCheck.Probe
