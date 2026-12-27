import AtgCheck.TagRouteBoards

/-! Splitting one ordered occurrence into paid and live cables. The untouched endpoints copy locally. The new partial contraction has exactly the requested integer row. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Kernel
open TensorRate TensorRate.Copy StageDescent Digit Substitution
variable {F Z : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {φ : Euc.Space k →ₗᵢ[ℝ] F} {L : Tensor.Layout F X}
  {m : ℕ} {A B : Cable k} {p : Substitution.Parameters}

variable {T : Tray p} {op : Blocks p}

namespace Board
variable {D : Board op A} {w : op.Word}

structure Output (D : Board op A) (B : Cable k) (w : op.Word) where
  paid : Cable k
  order : Cable.Wiring (B.add paid) (D.rest.add (D.forms.stock w))

namespace Output
variable (O : D.Output B w)

def gate : Matrix A B where
  paid := O.paid
  sign z :=
    let y := O.order.shuffle (z.1.2,z.2)
    let x := D.split z.1.1
    Cable.agree y.1 x.1 * D.forms.sign w (x.2,y.2)
  unit z := by
    simp only [Cable.agree]
    split
    · rw [one_mul];exact D.forms.signed w _
    simp

lemma run (i : A.Pins) : eval O.gate.table B.delta i =
    D.cut.spare i * op.tray.sumBits w (D.cut.place i) := by
  let f := fun y z => Cable.agree y (D.split i).1 * D.forms.sign w ((D.split i).2,z)
  refine Eq.trans ?_ ((O.order.contract f).trans ?_)
  · rw [eval]
    refine sum_congr rfl fun x _ => ?_
    change (∑ j, O.paid.delta j * f (O.order.shuffle (x,j)).1
      (O.order.shuffle (x,j)).2)*B.delta x = _
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by ring
  rw [Fintype.sum_eq_single (D.split i).1]
  · change _ = D.rest.delta (D.split i).1 * op.tray.sumBits w (D.forms.read (D.split i).2)
    rw [← D.forms.closed,eval,mul_sum]
    exact sum_congr rfl fun j _ => by simp [f,Cable.agree]; ring
  intro y e
  simp [f,Cable.agree,e]

lemma localGate (h : ∀ i, (D.forms.row i).situated φ) :
    O.gate.situated φ := by
  let src := ((A.layout φ).prod (B.layout φ)).prod (O.paid.layout φ)
  let old := fun z : (A.Pins × B.Pins) × O.paid.Pins => D.split z.1.1
  let fresh := fun z : (A.Pins × B.Pins) × O.paid.Pins => O.order.shuffle (z.1.2,z.2)
  have q : src.Local ((D.rest.layout φ).prod (D.forms.target.layout φ)) old :=
    fun _ _ _ e => D.located _ e.1.1
  have r : src.Local ((D.rest.layout φ).prod ((D.forms.stock w).layout φ)) fresh :=
    fun _ _ _ e => O.order.stays φ _ ⟨e.1.2,e.2⟩
  have a : src.Local (D.rest.layout φ) (fun z => (old z).1) :=
    fun _ _ _ e => (q _ e).1
  have b : src.Local (D.rest.layout φ) (fun z => (fresh z).1) :=
    fun _ _ _ e => (r _ e).1
  have c : src.Local ((D.forms.target.layout φ).prod ((D.forms.stock w).layout φ))
      (fun z => ((old z).2,(fresh z).2)) :=
    fun _ _ _ e => ⟨(q _ e).2,(r _ e).2⟩
  have d := (Cable.copies φ b a).mul ((Plates.situated h w).pull c)
  unfold Matrix.situated value
  simp only [gate,Int.cast_mul]
  exact d

end Output
end Board
end Kernel

end AtgCheck.TagRoute
