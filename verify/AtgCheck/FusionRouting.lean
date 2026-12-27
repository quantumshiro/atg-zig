import AtgCheck.FusionFactors

/-! A certificate with literal offsets and the correspondence between
old factors and dictionary children. No equality of total contractions
is required of the certificate. -/
noncomputable section
namespace AtgCheck.Fusion
open Motif Motif.Select Finset
open scoped Classical
variable {I O V X : Type} [Fintype I] [Fintype O] [Fintype V]

structure Wiring (c : I → Cell) (old : O → End c → End c → ℤ) (h : Choice c)
    (p : V → Position X) where
  formal : ℕ
  actual : ℕ
  src : Arguments c h ≃ Bits formal
  dst : (X × Private p) ≃ Bits actual
  address : Address (Fin formal) (Fin actual)
  omitted : ∀ a, address.index a = none →
    ∃ (i : I) (e : Fin 8) (j : Fin (headSize (h i).val (c i).code)) (w : Ordering c h i),
      Subsingleton (Ordering c h i) ∧
      (∀ y, src y a = (y.2 i).2 e j) ∧
      address.fixed a = codes (h i).val (c i).code (c i).copies w j
  order : Child p ≃ Factor O I
  reads : ∀ q j, entry p q j =
    original c old h (src.symm (address.cast (dst q))) (order j)

namespace Wiring
variable {c : I → Cell} {old : O → End c → End c → ℤ} {h : Choice c}
  {p : V → Position X} (r : Wiring c old h p)

omit [Fintype V] in
theorem support (y : Arguments c h) (ok : value c (product c old) h y ≠ 0) :
    r.address.valid (r.src y) := by
  intro a eq
  obtain ⟨i,e,j,w,unique,read,bit⟩ := r.omitted a eq
  rw [read,bit]
  exact congrFun (prescribed c _ h y ok i e w unique) j

def placement : Placement (value c (product c old) h) (opened p) :=
  r.address.place r.src r.dst _ _ r.support
    (fun q => regroup c old h p r.order q _ (r.reads q))

end Wiring

variable (c : I → Cell) (old : O → End c → End c → ℤ)
variable {Wire : Choice c → Type} [∀ h, Fintype (Wire h)]
  (p : (h : Choice c) → V → Position (Wire h))

theorem routed (r : ∀ h, Wiring c old h (p h)) (base : ℤ) :
    (2:ℚ)^base * (∑ a, product c old a a : ℤ) =
      ∑ h, ∑ l : Levels (p h), (2:ℚ)^(base + shift c h + weight (p h) l) * output (p h) l :=
  family c _ p (fun h => (r h).placement) base

end AtgCheck.Fusion
