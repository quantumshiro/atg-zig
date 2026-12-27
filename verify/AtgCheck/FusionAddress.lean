import AtgCheck.FusionCertificate

/-! A checkable partial permutation from the original demand halves
and supply bits to surviving and locally summed slots. The only
omitted original addresses are uniquely prescribed selectors. -/
noncomputable section
namespace AtgCheck.Fusion
open Finset
open scoped Classical

structure Address (A B : Type) where
  index : A → Option B
  origin : B → A
  fixed : A → Bool
  inverse : ∀ b, index (origin b) = some b
  unique : ∀ a b, index a = some b → origin b = a

namespace Address
variable {A B : Type} (p : Address A B)

def cast (x : B → Bool) (a : A) := ((p.index a).map x).getD (p.fixed a)

def valid (y : A → Bool) := ∀ a, p.index a = none → y a = p.fixed a

@[simp] theorem undo (x : B → Bool) (b : B) : p.cast x (p.origin b) = x b := by
  simp [cast,p.inverse]

theorem range (y : A → Bool) : p.valid y ↔ ∃! x, p.cast x = y := by
  constructor
  · intro h
    refine ⟨y ∘ p.origin,?_,?_⟩
    · funext a
      cases e : p.index a with
      | none => simp [cast,e,h a e]
      | some b => simp [cast,e,p.unique a b e]
    · rintro x rfl
      funext b
      simp
  rintro ⟨x,rfl,_⟩ a h
  simp [cast,h]

def embed : (B → Bool) ↪ (A → Bool) where
  toFun := p.cast
  inj' := by
    intro x y h
    funext b
    simpa using congrFun h (p.origin b)

variable {Y Z : Type} (old : Y ≃ (A → Bool)) (new : Z ≃ (B → Bool))

def place (f : Y → ℤ) (g : Z → ℤ)
    (support : ∀ y, f y ≠ 0 → p.valid (old y))
    (same : ∀ z, f (old.symm (p.cast (new z))) = g z) : Placement f g where
  assign := new.toEmbedding.trans (p.embed.trans old.symm.toEmbedding)
  factor := same
  cover y hy := by
    obtain ⟨x,h,_⟩ := (p.range _).mp (support y hy)
    refine ⟨new.symm x,?_⟩
    change old.symm (p.cast (new (new.symm x))) = y
    rw [Equiv.apply_symm_apply,h,Equiv.symm_apply_apply]

def check [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (idx : A → Option B) (orig : B → A) :=
  (∀ b, idx (orig b) = some b) ∧ (∀ a b, idx a = some b → orig b = a)

def checked {idx : A → Option B} {orig : B → A} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (h : check idx orig) (bits : A → Bool) :
    Address A B := ⟨idx,orig,bits,h.1,h.2⟩

end Address
end AtgCheck.Fusion
