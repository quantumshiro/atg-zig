import AtgCheck.MotifPin

/-! One occurrence as it appears inside a graph. Both endpoints of
both old wires are external arguments. A setting fixes the histogram.
The selector and the payload bits remain summed in the graph. -/
noncomputable section
namespace AtgCheck.Fusion
open Motif Motif.Select Finset
open scoped Classical

structure Cell where
  kinds : ℕ
  copies : ℕ
  a : Fin 2 → ℕ
  u : Fin 2 → ℕ
  enough : ∀ e, a e ≤ copies * u e
  data : Fin kinds → Fin 8 → ℕ
  code : Histogram.Code (Fin kinds)
  price : Fin kinds → ℤ
  maps : Ends u → Ends u → (k : Fin kinds) → Site → Chunk data k → ℤ
  valid : ∀ x y, (if x=y then (1:ℚ) else 0) =
    ∑ k, (2:ℚ)^price k * (∑ t, ∏ s, maps x y k s t : ℤ)

namespace Cell
variable (c : Cell)
abbrev End := Ends c.a
abbrev profiles := Histogram.profiles (Fin c.copies) (Fin c.kinds)
abbrev Menu := ↥c.profiles
abbrev Wire (h : c.Menu) := Payload h.val c.data × (Fin 8 → Bits (headSize h.val c.code))

def entry (x y : c.End) (h : c.Menu) (z : c.Wire h) (s : Site) :=
  localValue (codes h.val c.code c.copies) z.2 s
    (Select.data h.val c.data (mapsAt c.enough c.data c.maps x y) z.1 s)

def scalar (h : c.Menu) := Histogram.sum c.price h.val
def coefficient (x y : c.End) (h : c.Menu) := ∑ z, ∏ s, c.entry x y h z s

theorem expand (x y : c.End) :
    ∑ h : c.Menu, (2:ℚ)^c.scalar h * c.coefficient x y h =
      if x=y then 1 else 0 := by
  have e := occurrence c.enough c.data c.code c.price c.maps c.valid x y
  unfold coefficient scalar
  simp only [Fintype.sum_prod_type]
  rw [← e]
  exact (sum_attach c.profiles (fun h => (2:ℚ)^Histogram.sum c.price h *
    tensor h c.data c.code (mapsAt c.enough c.data c.maps x y))).trans
      (by rfl)

end Cell
end AtgCheck.Fusion
