import AtgCheck.RoutePair

/-! Actual factor split for Figure 5. A coordinate is the auxiliary
factor or one of the two parts of a controller/follower. A local
operation may consult the detour of an active label, never its chord. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Finset Radix Event AtgCheck.Circuit
variable {J K A I X V : Type}

abbrev Key (J : Type) := Bool ⊕ J
abbrev Cell (J : Type) := Option (Bool × Key J)

namespace Bank
variable (B : Bank J K)

def radix : Key J → Radix := Sum.elim B.controller B.follower

def digit (x : B.Store A) : ∀ i : Key J, (B.radix i).Label
  | .inl j => x.1 j
  | .inr j => x.2.1 j

def part (A : Type) : Cell J → Type
  | none => K × A
  | some (true,i) => Fin (B.radix i).u × Fin (B.radix i).h
  | some (false,i) => Fin (B.radix i).w

def assign (x : B.Store A) : ∀ i, B.part A i
  | none => x.2.2
  | some (true,i) => detour (B.digit x i)
  | some (false,i) => Radix.chord (B.digit x i)

def join (x : ∀ i, B.part A i) (i : Key J) :=
  (B.radix i).distribute.symm (x (some (true,i)),x (some (false,i)))

def merge (x : ∀ i, B.part A i) : B.Store A :=
  (fun j => B.join x (.inl j),fun j => B.join x (.inr j),x none)

lemma join_assign (x : B.Store A) (i) : B.join (B.assign x) i = B.digit x i :=
  (B.radix i).distribute.symm_apply_apply _

lemma digit_merge (x : ∀ i, B.part A i) (i : Key J) :
    B.digit (B.merge x) i = B.join x i := by cases i <;> rfl

lemma recover (x : ∀ i, B.part A i) :
    B.assign (B.merge x) = x := by
  funext i
  rcases i with _|⟨b,j⟩
  · rfl
  have e := (B.radix j).distribute.apply_symm_apply
    (x (some (true,j)),x (some (false,j)))
  change (B.radix j).distribute (B.join x j) = _ at e
  rw [← B.digit_merge x j] at e
  cases b
  · exact congrArg Prod.snd e
  exact congrArg Prod.fst e

lemma combine (x : B.Store A) : B.merge (B.assign x) = x :=
  Prod.ext (funext fun j => B.join_assign x (.inl j))
    (Prod.ext (funext fun j => B.join_assign x (.inr j)) rfl)

variable [Fintype K] [Fintype A]

def ports (A : Type) [Fintype A] : Ports (Cell J) (B.Store A) where
  alphabet := B.part A
  finite i := by
    rcases i with _|⟨b,j⟩
    · exact inferInstanceAs (Fintype (K × A))
    cases b <;> simp only [part] <;> infer_instance
  coords := ⟨B.assign,B.merge,B.combine,B.recover⟩

def uses (o : Operation) : Cell J → Prop
  | none => True
  | some (true,.inl i) => o.control i
  | some (true,.inr j) => o.follower (B.group j) ≠ .idle
  | some (false,_) => False

def Available (o : Operation) (p : Cell J → Plane)
    (z : Plane) : Prop :=
  ∀ i, B.uses o i → p i = z

def frozen (o : Operation) (x y : B.Store A) :=
  ∀ i, ¬ B.uses o i → B.assign x i = B.assign y i

def same (o : Operation) (x x' : B.Store A) :=
  ∀ i, B.uses o i → B.assign x i = B.assign x' i

omit [Fintype K] [Fintype A] in
lemma freeze {o : Operation} {x y : B.Store A} (h : B.frozen o x y) (i) :
    Radix.chord (B.digit x i) = Radix.chord (B.digit y i) :=
  h (some (false,i)) id

omit [Fintype K] [Fintype A] in
lemma quiet {o : Operation} {x y : B.Store A} (h : B.frozen o x y) (i)
    (unused : ¬B.uses o (some (true,i))) :
    B.digit x i = B.digit y i :=
  (B.radix i).distribute.injective (Prod.ext (h _ unused) (B.freeze h i))

end Bank
end AtgCheck.Route
