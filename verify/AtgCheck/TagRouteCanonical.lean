import AtgCheck.TagRouteOrigin

/-! The implementation yields the exact deterministic padded embedding. Stable packet sorting uses the previously proved lifting network with absolute exponent 8. -/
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

namespace Block
variable (f : Fin L → Fin d) (dummy : Fin d) (p : 0 < q) (t : 0 < b)

variable {W : Type} [Zero W] (h : q ≤ m) (fit : (slots q b+d)*b ≤ m)
  (x : Fin L → W)

lemma origin (j : Fin (packets L q d b*b))
    (nz : output f dummy p t h fit x j ≠ 0) :
    ∃ i : Fin L, place f dummy p t i = j := by
  obtain ⟨i,a⟩ := block_origin f dummy p t h fit x
    (Stable.perm (key f dummy p t) (unflat j).1) (unflat j).2 nz
  have v : box f dummy p t i = Stable.perm (key f dummy p t) (unflat j).1 := congrArg Prod.fst a
  have u := congrArg Prod.snd a
  change within f dummy p t i = (unflat j).2 at u
  refine ⟨i,?_⟩
  change next f dummy p t i = j
  rw [next,v,u,Equiv.symm_apply_apply,linear]

theorem canonical :
    output f dummy p t h fit x = Complete.fill (place f dummy p t) x := by
  funext j
  by_cases w : j ∈ Complete.used (place f dummy p t)
  · obtain ⟨i,rfl⟩ := w
    rw [forward,Complete.read]
  rw [Complete.zero _ _ w]
  exact not_ne_iff.mp (fun nz => w (origin f dummy p t h fit x j nz))

end Block

namespace Device
open AtgCheck.Column

theorem lifted (large : 4 ≤ g) (many : 2^g ≤ m) (len : m ≤ (2^g)^a) :
    ∃ work, Plan g (Nat.clog 2 m) work ∧
    work.calls*2^g ≤ 8*m*a^8 ∧
    ∀ f : Fin m → Fin d, ∃ y, Circuit (Tag.device (Key (Fin d) m) g) work
      (pad (r:=2^Nat.clog 2 m) f) y ∧
      ∀ i : Fin m, y (Fin.castLE (Nat.le_pow_clog (by decide : 1<2) m) i) =
        ↑(toLex (f (Stable.perm f i),Stable.perm f i)) := by
  obtain ⟨w,e,c,v⟩ := Tag.lifting (R:=Fin d) large many
  exact ⟨w,e,(c a len).2,v⟩

end Device
end Radix

end AtgCheck.TagRoute
