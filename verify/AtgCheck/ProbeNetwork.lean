import AtgCheck.ProbeCoverage

/-! The core is fixed before probes are installed. A root tests exactly the constraints with both endpoints in its ball in the undirected core metric, including catalyst equalities. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

inductive Kind
  | fixed | move | radial | diagonal
  deriving DecidableEq

instance : Fintype Kind := ⟨{.fixed,.move,.radial,.diagonal},by intro i;cases i <;> simp⟩

def Kind.cost (M : ℝ) : Kind → ℝ
  | .fixed => 0
  | .move => 1
  | .radial => M
  | .diagonal => (⌈√2*M⌉ : ℤ)

lemma Kind.nn (h : 0 ≤ M) (i : Kind) : 0 ≤ i.cost M := by
  cases i <;> simp only [cost]
  · exact le_rfl
  · exact zero_le_one
  · exact h
  · exact (mul_nonneg (Real.sqrt_nonneg _) h).trans (Int.le_ceil _)

structure Network (X I : Type) where
  link : X → X → Kind → Prop
  pair : I → X × X
  catalyst : X → X → Prop

namespace Network
variable (B : Network X I) (x : X) {r s : ℕ} {y z : X}

def Near (x y : X) := ∃ u, B.link x y u ∨ B.link y x u

def Reach (B : Network X I) (x : X) : ℕ → X → Prop
  | 0, y => y = x
  | r+1,y => B.Reach x r y ∨ ∃ z, B.Reach x r z ∧ B.Near z y

abbrev Sites (r : ℕ) := {y // B.Reach x r y}

variable {B x}

lemma Reach.mono (h : B.Reach x r y) (b : r ≤ s) : B.Reach x s y := by
  induction b with
  | refl => exact h
  | step _ ih => exact Or.inl ih

lemma root (B : Network X I) (x : X) (r : ℕ) : B.Reach x r x :=
  Reach.mono (r:=0) (show B.Reach x 0 x from rfl) (Nat.zero_le _)

lemma Reach.more (h : B.Reach x r y) (e : B.Near y z) :
    B.Reach x (r+1) z := Or.inr ⟨y,h,e⟩

variable (B x) (r : ℕ) (extra : X → X → Prop)

def Test (y z : X) (u : Kind) := B.link y z u ∨ u = .move ∧ extra y z

abbrev Links := {e : B.Sites x r × B.Sites x r × Kind // B.Test extra e.1 e.2.1 e.2.2}

abbrev Demands :=
  {i // B.Reach x r (B.pair i).1 ∧ B.Reach x r (B.pair i).2} ⊕
    {a : B.Sites x r × B.Sites x r // B.catalyst a.1 a.2}

def endpoints (u : B.Links x r extra) : B.Sites x r × B.Sites x r := (u.val.1,u.val.2.1)

lemma path (y : B.Sites x r) :
    Relation.ReflTransGen (Adjacent (B.endpoints x r extra)) ⟨x,B.root x r⟩ y := by
  obtain ⟨y,h⟩ := y
  suffices ∀ n, ∀ en : n ≤ r, ∀ y (h : B.Reach x n y),
      Relation.ReflTransGen (Adjacent (B.endpoints x r extra))
        ⟨x,B.root x r⟩ ⟨y,h.mono en⟩ from this r le_rfl y h
  intro n
  induction n with
  | zero =>
    intro _ y h
    change y=x at h
    subst y
    exact .refl
  | succ n ih =>
    intro l y h
    have u := (Nat.le_succ n).trans l
    rcases h with e|⟨z,hz,t,v⟩
    · exact ih u y e
    apply Relation.ReflTransGen.tail (ih u z hz)
    let w : B.Sites x r := ⟨y,(hz.more ⟨t,v⟩).mono l⟩
    rcases v with d|d
    · exact ⟨⟨(⟨z,hz.mono u⟩,w,t),Or.inl d⟩,Or.inl rfl⟩
    · exact ⟨⟨(w,⟨z,hz.mono u⟩,t),Or.inl d⟩,Or.inr rfl⟩

def ball (M : ℝ) (h : 0 ≤ M) : Ball (B.Sites x r) (B.Demands x r) (B.Links x r extra) where
  pair := Sum.elim (fun i => (⟨(B.pair i.val).1,i.property.1⟩,⟨(B.pair i.val).2,i.property.2⟩))
    Subtype.val
  link := B.endpoints x r extra
  length i := i.val.2.2.cost M
  nonneg _ := Kind.nn h _
  connected y z := by
    have rev : Std.Symm (Adjacent (B.endpoints x r extra)) := ⟨by
      rintro a b ⟨i,e⟩
      exact ⟨i,e.symm⟩⟩
    exact (Relation.ReflTransGen.stdSymm.symm _ _ (B.path x r extra y)).trans
      (B.path x r extra z)

variable [Fintype X] [Fintype I]

def scope (M : ℝ) (h : 0 ≤ M) : Scope I where
  X := B.Sites x r
  D := B.Demands x r
  E := B.Links x r extra
  ball := B.ball x r extra M h
  key := Sum.elim (fun i => Sum.inl i.val) (fun _ => Sum.inr (2*M))

end Network

end AtgCheck.Probe
