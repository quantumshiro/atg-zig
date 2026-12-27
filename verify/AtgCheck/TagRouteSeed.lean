import AtgCheck.TagRouteUnpaid

/-! The initial kernel is a partial function. Its mass is at most one, every check is local, and closure gives the selected permutation branch. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Call
open TensorRate TensorRate.Copy StageDescent
variable {F Z : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (φ : Euc.Space k →ₗᵢ[ℝ] F) (axis : Z → Fin k)
  {g w : ℕ}

variable [Fintype Z] [Fintype J]

variable (e : Tags J g)

def seed : Kernel.Table (Row J Z g w) (live axis J g w).Pins :=
  fun t => active e t.1 * Cable.agree t.2 (assign axis e t.1)

lemma seedValue (x : Row J Z g w) :
    Kernel.eval (seed axis e) (live axis J g w).delta x = ∏ j, (x j).fixed (e j) := by
  rw [← uncut axis,Kernel.eval,Fintype.sum_eq_single (assign axis e x)]
  · simp [seed,Cable.agree]
  intro i u
  simp [seed,Cable.agree,u]

lemma seedMass : Kernel.mass (seed (w:=w) axis e) 0 := by
  intro x
  rw [Fintype.sum_eq_single (assign axis e x)]
  · by_cases h : agree e x <;> simp [seed,Cable.agree,active,h]
  intro i u
  simp [seed,Cable.agree,u]

lemma seedPlace :
    Frame.cost ((cell φ axis J g w).prod ((live axis J g w).layout φ))
      (Kernel.value (seed axis e)) 0 := by
  let A := live axis J g w
  let L := (cell φ axis J g w).prod (A.layout φ)
  have a : L.At (0:F) (Kernel.value fun x => active e x.1) := by
    intro x y h
    have d : agree e x.1 ↔ agree e y.1 := by
      unfold agree
      have f (j : J) := ((atEnds φ axis (x.1 j) (y.1 j) 0).mp (h.1 j)).1 rfl
      simp_rw [f]
    simp only [Kernel.value,active,d]
  have b : L.Local (A.layout φ) Prod.snd := fun _ _ _ h => h.2
  have c : L.Local (A.layout φ) (fun x => assign axis e x.1) :=
    fun s _ _ h => assigned φ axis e s h.1
  have f := a.pure.mul (Cable.copies φ b c)
  have d : L.Pure (Kernel.value (seed axis e)) := by
    rw [show Kernel.value (seed (w:=w) axis e) =
        (fun x => Kernel.value (fun u : Row J Z g w × A.Pins => active e u.1) x *
          Kernel.value (fun u => Cable.agree u.2 (assign axis e u.1)) x) from
        funext fun _ => Int.cast_mul ..]
    exact f
  intro p
  have t : Fits p.1 1 0 := fun _ => p.1.one.le
  exact t.res (Obj.Res.pure one_ne_zero d)

end Call

end AtgCheck.TagRoute
