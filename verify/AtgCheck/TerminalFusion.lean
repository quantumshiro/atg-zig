import AtgCheck.TerminalNetwork

/-! Composition of the six-point identity with the signed RAM
compiler. The interface to the new positions is checked at each
postfix tree and at each address. It does not use a premise on the
signed sums of the two graphs. -/
noncomputable section
namespace AtgCheck.Terminal
open Finset Fusion
open scoped Classical

variable {I O V X T : Type} [Fintype I] [Fintype O] [Fintype V] [Fintype T]
  (c : I → Cell) (s : Choice c → ℕ)
  (p : ∀ h, V → Position (Fin (s h) → Bool))

abbrev Setting := Σ h : Choice c, Levels (p h)
def exponent (base : ℤ) (i : Setting c s p) := base + shift c i.1 + weight (p i.1) i.2

structure Readback (x : X → Bool) (T : Type) where
  d : ∀ i : Setting c s p, Network V X T (s i.1)
  digits : ∀ i v, let q := p i.1 v
    (d i).table v = Tasks.gate q.width q.summed (i.2 v).val q.children
  addresses : ∀ i m v, (d i).row x m v = (p i.1 v).args m

namespace Readback
variable {c s p} {x : X → Bool} (r : Readback c s p x T)

omit [Fintype I] [Fintype T] in
theorem factor (i : Setting c s p) (m : Fin (s i.1) → Bool) :
    (r.d i).factor x m = ∏ v, (p i.1 v).result m (i.2 v) := by
  refine prod_congr rfl fun v _ => ?_
  rw [r.digits,r.addresses]
  rfl

def descriptors (base : ℤ) :=
  desc (exponent c s p base) (program (s:=fun i : Setting c s p => s i.1) r.d x)

theorem execute (base : ℤ) (old : O → End c → End c → ℤ)
    (w : ∀ h, Wiring c old h (p h)) :
    (IslandRam.Cells.direct (r.descriptors base)).signed =
      (2:ℚ)^base * (∑ a, product c old a a : ℤ) ∧
    ((IslandRam.Cells.direct (r.descriptors base)).support.card:ℤ) =
      ∑ h, ∑ l : Levels (p h), ∑ m, |∏ v, (p h v).result m (l v)| := by
  obtain ⟨a,b⟩ := ram (s:=fun i : Setting c s p => s i.1) r.d (exponent c s p base) x
  refine ⟨a.trans ?_,b.trans ?_⟩
  · rw [routed c old p w base]
    unfold Setting
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun h _ => sum_congr rfl fun l _ => ?_
    simp only [r.factor,exponent,output]
  unfold Setting
  rw [Fintype.sum_sigma]
  simp only [r.factor]

end Readback
end AtgCheck.Terminal
