import AtgCheck.TagRoutePadding
import AtgCheck.CompactBanks

/-! On a nonempty batch the switch is enabled. An empty batch forces the prescribed identity addresses and all-zero words at both ends. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Complete
variable {m : ℕ} (src dst : I ↪ Fin m)

variable {W : Type} [Zero W]

lemma empty [IsEmpty I] : address src dst = Equiv.refl _ := by
  have t : Valid src dst id := ⟨Function.bijective_id, isEmptyElim,
    fun _ _ _ _ h => h⟩
  exact Equiv.ext fun i => congrFun ((canonical_iff src dst _).mp t).symm i

lemma blank [IsEmpty I] (x : I → W) : fill dst x = 0 := by
  funext i
  exact zero dst x (fun t => by obtain ⟨j,_⟩ := t; exact isEmptyElim j)

theorem switched (on : Bool) (enable : on = true ↔ Nonempty I) (x : I → W) :
    Tag.Switch on (address src dst) (fill src x) (fill dst x) := by
  cases on with
  | true => exact transports src dst x
  | false =>
    have : IsEmpty I := not_nonempty_iff.mp (mt enable.mpr Bool.false_ne_true)
    exact ⟨by rw [empty];rfl,blank src x,blank dst x⟩

theorem unique (on : Bool) (enable : on = true ↔ Nonempty I) (x y : I → W)
    (p : Fin m → Fin m) :
    Valid src dst p ∧ Tag.Switch on p (fill src x) (fill dst y) ↔
    p = address src dst ∧ y = x := by
  refine ⟨fun h => (routed src dst x y p).mp ⟨h.1,h.2.valid⟩,?_⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨valid ..,switched src dst on enable _⟩

end Complete

end AtgCheck.TagRoute
