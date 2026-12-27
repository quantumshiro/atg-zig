import AtgCheck.TagRouteSwitch

/-! One bounded-degree compaction bank per side suffices uniformly over the active links. For each fixed setting, the data and auxiliary tags have exactly one extension. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Compactor
open AtgCheck.Compact
variable {m c M : ℕ} [Fintype I] (A : Banks n m c M) (hn : 0 < n) (hc : 0 < c)

def chosen (r : I ↪ Fin n) (a : I ↪ Fin m) := ∀ i, Adjacent A (r i) (a i)

include hn hc in
theorem assign (r : I ↪ Fin n) (low : Fintype.card I ≤ m/2) :
    ∃ a : I ↪ Fin m, chosen A r a := by
  let s := univ.map r
  have t (i : I) : r i ∈ s := mem_map.mpr ⟨i,mem_univ _,rfl⟩
  obtain ⟨f,a,b⟩ := A.assign hn hc s (by simpa [s] using low)
  exact ⟨⟨fun i => f (r i),fun i j e => r.injective (a (t i) (t j) e)⟩,fun i => b (r i) (t i)⟩

include hn hc in
theorem both (src dst : I ↪ Fin n) (low : Fintype.card I ≤ m/2) :
    ∃ a b : I ↪ Fin m, chosen A src a ∧ chosen A dst b ∧
    ∀ (W : Type) [Zero W] (on : Bool), (on = true ↔ Nonempty I) → ∀ x : I → W,
    ∃! r : (Fin m → Fin m) × (I → W),
      Complete.Valid a b r.1 ∧ Tag.Switch on r.1 (Complete.fill a x) (Complete.fill b r.2) := by
  obtain ⟨a,u⟩ := assign A hn hc src low
  obtain ⟨b,v⟩ := assign A hn hc dst low
  refine ⟨a,b,u,v,?_⟩
  intro W _ on enable x
  refine ⟨(Complete.address a b,x),⟨Complete.valid ..,Complete.switched a b on enable _⟩,?_⟩
  rintro ⟨q,y⟩ valid
  exact Prod.ext ((Complete.unique a b on enable x y q).mp valid).1
    ((Complete.unique a b on enable x y q).mp valid).2

omit [Fintype I] in
lemma supply (r : ℕ) (p : 0 < r) (size : 128 ≤ m) (cap : n ≤ r*m) :
    Nonempty (Banks n m (32*r) (m/16)) := by
  apply banks (by positivity) size rfl
  have e : m ≤ 32*(m/16) := by omega
  exact cap.trans ((Nat.mul_le_mul_left _ e).trans_eq (by ring))

end Compactor

end AtgCheck.TagRoute
