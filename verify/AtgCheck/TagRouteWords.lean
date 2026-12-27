import AtgCheck.TagRouteTray

/-! Flattening both binary masks and each symbol choice into one order word. The per-word product is a single integer times a power of two. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Digit
open Templates Substitution
variable {p : Parameters}

namespace Tray
variable (Z : Tray p)

abbrev Payload (f g : Z.Flags) := ∀ i, (Z.block i).Glyph (f i) (g i)
abbrev Address := Σ f g : Z.Flags, Z.Payload f g

def word (x : Z.Address) : Z.Word := fun i => ⟨(x.1 i,x.2.1 i),x.2.2 i⟩

def split : Z.Address ≃ Z.Word where
  toFun := Z.word
  invFun w := ⟨fun i => (w i).1.1,fun i => (w i).1.2,fun i => (w i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma one (x : Z.Input) (f g : Z.Flags) (u : Z.Payload f g) :
    (∏ i, (2:ℚ)^(Z.block i).power (f i) (g i) (u i) *
      (Z.block i).data (f i) (g i) (u i) (x i)) =
    (2:ℚ)^Z.sumPower (Z.word ⟨f,g,u⟩) * Z.sumBits (Z.word ⟨f,g,u⟩) x := by
  rw [prod_mul_distrib,Histogram.powers,← Int.cast_prod]
  rfl

lemma expand (f g : Z.Flags) (x : Z.Input) :
    (∏ i, (Z.block i).channel (f i) (g i) (x i)) =
      ∑ u : Z.Payload f g, (2:ℚ)^Z.sumPower (Z.word ⟨f,g,u⟩) *
        Z.sumBits (Z.word ⟨f,g,u⟩) x := by
  simp only [Strip.channel]
  rw [Fintype.prod_sum]
  exact sum_congr rfl (fun u _ => Z.one x f g u)

lemma masks (f g : Z.Flags) (x : Z.Input) (j : ℤ) :
    (if threshold p j then (2:ℚ)^j * (if Z.test f then
      if Z.test g then ∏ i, (Z.block i).channel (f i) (g i) (x i) else 0 else 0)
      else 0) =
      ∑ u : Z.Payload f g, Z.output j (Z.word ⟨f,g,u⟩) x := by
  have e (u : Z.Payload f g) :
      Z.keep (Z.word ⟨f,g,u⟩) = (Z.test f ∧ Z.test g) := rfl
  rw [expand]
  by_cases o : threshold p j <;> by_cases a : Z.test f <;> by_cases b : Z.test g <;>
    simp [output,e,o,a,b,mul_sum,zpow_add₀ (by norm_num : (2:ℚ) ≠ 0),mul_assoc]

end Tray
end Digit

end AtgCheck.TagRoute
