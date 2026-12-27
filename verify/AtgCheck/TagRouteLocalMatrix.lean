import AtgCheck.TagRouteTraceCut

/-! A fixed ordered word induces a matrix from old endpoints to new endpoints. Every paid binary link is contracted, and the only other factors are signed local gates. -/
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

structure Matrix (A B : Cable k) where
  paid : Cable k
  sign : (A.Pins × B.Pins) × paid.Pins → ℤ
  unit : ∀ z, |sign z| ≤ 1

namespace Matrix
variable (G : Matrix A B)

def table : Table A.Pins B.Pins := fun x =>
  ∑ i, G.paid.delta i*G.sign (x,i)
def bits := 2*(Fintype.card B.Bit + Fintype.card G.paid.Bit)

def situated (φ : Euc.Space k →ₗᵢ[ℝ] F) :=
  (((A.layout φ).prod (B.layout φ)).prod (G.paid.layout φ)).Pure (value G.sign)

theorem bounded : mass G.table G.bits := by
  intro x
  have a : ∀ y : B.Pins, |(G.table (x,y):ℝ)| ≤ (Fintype.card G.paid.Pins:ℝ) := by
    intro y
    rw [table,Int.cast_sum]
    refine (abs_sum_le_sum_abs ..).trans ?_
    rw [← card_univ,← nsmul_one (A:=ℝ)]
    refine sum_le_card_nsmul _ _ 1 (fun i _ => ?_)
    have u : |(G.sign ((x,y),i):ℝ)| ≤ 1 := by exact_mod_cast G.unit _
    rw [Cable.delta]
    split <;> simp [u]
  refine le_trans (sum_le_card_nsmul univ _ _ fun i _ => a i) ?_
  rw [card_univ,nsmul_eq_mul,Cable.card,Cable.card,bits,mul_add,pow_add]
  push_cast
  exact le_rfl

theorem price (loc : G.situated φ) :
    Frame.cost ((A.layout φ).prod (B.layout φ)) (value G.table) (G.paid.cost φ) := by
  intro q
  apply (G.paid.price φ q).res
  apply Obj.res_obj.mpr
  let f : (A.Pins × B.Pins) × G.paid.Pins → G.paid.Pins := Prod.snd
  have i : (((A.layout φ).prod (B.layout φ)).prod (G.paid.layout φ)).Local
      (G.paid.layout φ) f := fun _ _ _ e => e.2
  have d := Tensor.Layout.res_pull_contract (value G.paid.delta) i loc
  have e : (fun x : A.Pins × B.Pins => ∑ j, value G.paid.delta (f (x,j)) * value G.sign (x,j)) =
      value G.table := by ext; simp [table,f,value]
  rw [e] at d
  exact d

end Matrix
end Kernel

end AtgCheck.TagRoute
