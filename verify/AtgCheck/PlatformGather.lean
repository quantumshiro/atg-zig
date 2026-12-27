import AtgCheck.PlatformCenter
import AtgCheck.PlatformSeed

noncomputable section
namespace AtgCheck.TagRoute.Call.Center
open OAI.NumberTheory.Transcendence Tensor TensorRate TensorRate.Copy
open OAI.NumberTheory.HeckeWeil.Flats
open StageDescent Finset
open scoped Classical

variable {E k g w : ℕ} {I J : Type} [Fintype I] [Fintype J]
  (v : Fin E → Euc.Space k) (geo : Geometry) {win : Window}
  (f : Point E → I → ℤ) (bound : ∀ x i, Coeff 0 (f x i))
  (room : 2^(2*E)*Fintype.card I ≤ 2^win.bits)
include bound room in
def exterior (J : Type) (g w : ℕ) : Exterior win (Point E) (Unit → Row J Empty g w) where
  Path := Point E × I
  Desc := Unit
  owner _ := ()
  old _ := 0
  sign := sign f
  pins _ _ := Seed.pins J g w
  count := by rw [Fintype.card_prod,card]; exact room
  unit p x := by
    unfold sign
    split
    · exact bound _ _
    rw [Int.cast_zero]
    exact Coeff.zero

def patch (unit : ∀ j, ‖v j‖ = 1) (J : Type) [Fintype J] (g w : ℕ)
    (d : (exterior f bound room J g w).Desc) :
    Protocol.Patch (exterior f bound room J g w) d (Empty.elim : Empty → Fin k)
      (frame v).layout geo E where
  splice := splice geo E
  board := Layout.atom 0 _
  φ _ := LinearIsometry.id
  center _ := 0
  cells _ t _ _ _ := Layout.refl _ t _
  Edge := Fin E × Fin 2
  ends := ends v geo
  route := Prod.fst
  bill := bill v geo unit
  addr x e := (x.1 e.1 e.2,x.2.1 e.1 e.2)
  ports e := by
    intro t x y h
    constructor
    · intro eq
      exact h.1 ((frame v).loc e.1 e.2) eq.symm e.1 e.2 rfl
    · intro eq
      exact congrArg (fun p : Point E × I => p.1 e.1 e.2) (h.2 eq)
  weight x := (f x.2.1 x.2.2:ℝ)
  gates := by
    apply Layout.At.pure (s:=0)
    intro x y h
    exact congrArg (fun p : Point E × I => (f p.1 p.2:ℝ)) (h.2 rfl)
  signed x p := by
    split
    · exact joined f p x
    next h => exact (h (Subsingleton.elim (α:=Unit) _ _)).elim

end AtgCheck.TagRoute.Call.Center
