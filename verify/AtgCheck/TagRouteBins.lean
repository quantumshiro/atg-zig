import AtgCheck.TagRouteBatches

/-! Pack predetermined bundles up to capacity 2h, preserving the input order. Every sealed group has mass greater than h, so even the last incomplete group is paid for. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Packing
variable {w h b m u v : ℕ}

structure Bins (I : Type) where
  current : List I
  done : List (List I)

namespace Bins
variable (a : I → ℕ)

def mass (xs : List I) := (xs.map a).sum
def groups (B : Bins I) := B.current :: B.done

def add (h : ℕ) (x : I) (B : Bins I) := if a x + mass a B.current ≤ 2*h then
    Bins.mk (x :: B.current) B.done
  else Bins.mk [x] B.groups

def pack (h : ℕ) (xs : List I) := xs.foldr (add a h) ⟨[],[]⟩

structure Good (h : ℕ) (xs : List I) (B : Bins I) : Prop where
  inputs : B.groups.flatten = xs
  fits : mass a B.current ≤ 2*h
  large : ∀ g ∈ B.done, h < mass a g ∧ mass a g ≤ 2*h

theorem valid (xs : List I) (small : ∀ x ∈ xs, a x ≤ h) :
    Good a h xs (pack a h xs) := by
  induction xs with
  | nil => exact ⟨rfl,by simp [pack,mass],by simp [pack]⟩
  | cons x xs ih =>
    have B := ih (fun i t => small i (List.mem_cons_of_mem x t))
    have u := small x (by simp)
    change Good a h (x::xs) (add a h x (pack a h xs))
    unfold add
    split
    next le =>
      refine ⟨?_,?_,B.large⟩
      · simpa [groups] using congrArg (x :: ·) B.inputs
      simpa [mass] using le
    next gt =>
      refine ⟨?_,by simp [mass]; omega,?_⟩
      · simpa [groups] using congrArg (x :: ·) B.inputs
      intro g e
      rcases List.mem_cons.mp e with rfl|t
      · exact ⟨by omega,B.fits⟩
      exact B.large g t

lemma flattened (g : List (List I)) :
    mass a g.flatten = (g.map (mass a)).sum := by
  induction g <;> simp_all [mass]

lemma closed (g : List (List I)) (large : ∀ y ∈ g, h < mass a y) :
    g.length*h ≤ mass a g.flatten := by
  rw [flattened]
  induction g with
  | nil => simp
  | cons x g ih =>
    have e := large x (by simp)
    have l := ih (fun y t => large y (List.mem_cons_of_mem x t))
    simp [add_mul]
    omega

theorem count {xs : List I} {B : Bins I} (ok : Good a h xs B) :
    B.groups.length*h ≤ mass a xs + h := by
  have e := closed a B.done (fun g t => (ok.large g t).1)
  have q : mass a xs = mass a B.current + mass a B.done.flatten := by
    simp [← ok.inputs,mass,groups]
  simp only [groups,List.length_cons,add_mul,one_mul]
  omega

end Bins
end Packing

end AtgCheck.TagRoute
