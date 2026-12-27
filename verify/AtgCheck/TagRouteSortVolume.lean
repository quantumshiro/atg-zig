import AtgCheck.TagRouteSortCost

/-! Delayed physical volume over all passes. Every work count is taken from a lifting network with stable sorting and one uniquely verified pair of local calls for each block. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Radix
open Packing
variable {L q d b m g a r : ℕ}

namespace Plan
variable {j : ℕ} (P : Plan q b r n j g a)

def stage (i : Fin j) := (P.hardware i.isLt).choose
def slotsUsed := ∑ i : Fin j, calls q b r n i (P.stage i) * 2^g
def volume (w : ℕ) := P.slotsUsed*w

lemma step (i : Fin j) :
    calls q b r n i (P.stage i) * 2^g ≤ 14*n :=
  (P.hardware i.isLt).choose_spec.2.1

theorem bound (w : ℕ) : P.volume w ≤ 14*j*n*w := by
  apply Nat.mul_le_mul_right
  have t := sum_le_card_nsmul univ (fun i : Fin j => calls q b r n i (P.stage i) * 2^g)
    (14*n) fun i _ => P.step i
  rw [card_univ,Fintype.card_fin,smul_eq_mul] at t
  exact t.trans_eq (by ring)

theorem sort (i : Fin j) (f : Fin (packets q b r n i) → Fin (r+1)) :
    ∃ y, Column.Circuit (Tag.device (Column.Key (Fin (r+1)) (packets q b r n i)) g)
      (P.stage i) (Column.pad (r:=2^Nat.clog 2 (packets q b r n i)) f) y ∧
    ∀ k, y (Fin.castLE (Nat.le_pow_clog (by decide : 1<2) _) k) =
        ↑(toLex (f (Stable.perm f k),Stable.perm f k)) :=
  (P.hardware i.isLt).choose_spec.2.2 f

theorem localCalls {W : Type} [Zero W] (f : Fin q → Fin (r+1)) (x : Fin q → W) :
    ∃! u, Device.aligned P.pack
      (show q ≤ 2^g by rw [← P.height]; omega)
      (show (slots q b+(r+1))*b ≤ 2^g by rw [← P.height]; exact P.toEnvelope.fit)
      f x u := by
  simp only [Device.unique]
  exact ⟨_,rfl,fun _ e => e⟩

end Plan
end Radix

end AtgCheck.TagRoute
