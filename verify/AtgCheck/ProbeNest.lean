import AtgCheck.ProbeNested

/-! Each entering tile terminates at its colored position. The intervening old cable sends that position to the first inner tile. Exiting uses the opposite identification. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

variable {G B Y R S J L H : Type} {n N D K W q : ℕ}

namespace Ribbon
variable {A : Type} (F : Ribbon L) (low : Y ↪ B × A) (reg : L ≃ B × A)

variable [Fintype A] [Fintype B] {f g : R → Y} {a b : R → L}

def nest (pos : 0 < N) (t : F.Trip a b N)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (e : ∀ i, (low (f i)).1 = (reg (a i)).1) (d : ∀ i, (reg (b i)).1 = (low (g i)).1) :
    (F.wrap low reg).Trip f g (N+2) where
  entry := F.turn (low ∘ f) t.entry (reg ∘ b)
  leave := F.turn (reg ∘ a) t.leave (low ∘ g)
  start_unique := F.turn_inj _ _ _ (low.injective.comp hf) t.start_unique (reg.injective.comp hb)
  end_unique := F.turn_inj _ _ _ (reg.injective.comp ha) t.end_unique (low.injective.comp hg)
  same := F.turn_block low reg _ _ _ _ _ _ e t.same d
  first := by
    intro i j h
    have z : j = 0 := Fin.ext h
    rw [z,turn_first]
    exact ⟨.inl (f i),rfl,rfl⟩
  middle := by
    intro i j k h
    rcases blocks j with rfl|⟨u,rfl⟩|rfl <;> rcases blocks k with rfl|⟨v,rfl⟩|rfl <;>
      simp only [Fin.val_zero,Fin.val_succ,Fin.val_castSucc,Fin.val_last] at h <;> try omega
    · rw [turn_first,turn_mid]
      exact F.bridge low reg (t.first i v (by omega))
    · rw [turn_mid,turn_mid]
      exact F.bridge low reg (t.middle i u v (by omega))
    · rw [turn_mid,turn_back]
      exact F.bridge low reg (t.last i u (by omega))
  last := by
    intro i j h
    have z : j = (Fin.last N).succ := Fin.ext (by simp;omega)
    rw [z,turn_back]
    exact ⟨.inr (.inr (g i)),rfl,rfl⟩

end Ribbon

end AtgCheck.Probe
