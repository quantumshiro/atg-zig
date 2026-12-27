import AtgCheck.PlatformNumerical

/-! Synthesize a ternary table on three pins from the graph of
permitted observations. Unreachable rows default to zero. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge
open OAI.NumberTheory.Transcendence TensorRate TensorRate.Copy
open StageDescent Filter Finset StageDescent.Series
open scoped Classical

namespace BitTask
variable {k : ℕ} {I : Type} (input : I → Word k) (accept : I → Prop)

def gate (p : Fin 3 → Fin k) : Link.Op k where
  pins := p
  rule w := if ∃ i, input i ∘ p = w ∧ accept i then 1 else 0
  bounded w := by split <;> norm_num

def Determines (p : Fin 3 → Fin k) :=
  ∀ i j, input i ∘ p = input j ∘ p → (accept i ↔ accept j)

theorem gate_iff (p : Fin 3 → Fin k) :
    Determines input accept p ↔ ∀ i,
      Link.test (gate input accept p) (input i) = if accept i then 1 else 0 := by
  constructor
  · intro ok i
    have iff : (∃ j, input j ∘ p = input i ∘ p ∧ accept j) ↔ accept i :=
      ⟨fun ⟨j,e,h⟩ => (ok j i e).mp h,fun h => ⟨i,rfl,h⟩⟩
    simp only [Link.test,gate,iff]
  · intro correct i j h
    have eq := (correct i).symm.trans ((congrArg (gate input accept p).rule h).trans (correct j))
    split_ifs at eq <;> simp_all

def check {X : Type} {n l : ℕ} {pins : Link.View X (Word k) n l}
    (rule : X → Word l → Prop) (i : Fin n) (p : Fin 3 → Fin k)
    (ok : Determines (Function.uncurry (pins i)) (Function.uncurry rule) p) :
    Link.Readable pins rule where
  worker := i
  check := gate (Function.uncurry (pins i)) (Function.uncurry rule) p
  eval x z := (gate_iff _ _ _).mp ok (x,z)

def gates (op : Link.Op k) : Option Unit → List (Link.Op k)
  | none => []
  | some _ => [op]

theorem score {B X : Type} (f : B → X → Bool) (b : B) (x : X)
    (r : (read f).graph.Wire) (op : Link.Op k) (w : Option Unit → Word k)
    (h : Link.test op (w (some ())) = if f b x then 1 else 0) (j : (read f).Job) :
    Product.scores (w j) (gates op j) = (read f).eval j b x r := by
  change Option Unit at j
  cases j with
  | none => rfl
  | some a =>
    cases a
    change Product.scores (w (some ())) [op] =
      ports.perTask block.keys (fun _ => f b x) (fun i : Fin 0 => r i) ()
    have ok : ports.Covers block.keys := block.covers
    have e : ∀ i, ports.owner i = () := fun _ => rfl
    simp only [Tasks.Ports.perTask,e,filter_true,Fintype.prod_unique]
    rw [ports.agrees ok]
    have rhs : Tasks.answer (ports.packet (fun _ => f b x) (fun i : Fin 0 => r i) ()) =
        if f b x then 1 else 0 := by cases f b x <;> rfl
    rw [rhs]
    simpa only [Product.scores,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      Link.test] using h

end BitTask
end AtgCheck.Feedback.Bridge
