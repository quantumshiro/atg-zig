import AtgCheck.TagRouteReindex

/-! One finite advice table per tuple of site and incidence counts. Only endpoint arrays and bounded tick labels index the table, so changing link lengths or the ambient permutation cannot change its size. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Motif
local instance : Laws := Laws.hwAssembled
variable {D E : Type} {B : Ball X D E} {x y : D → ℝ} {h q : ℕ}

namespace Picture
variable [Fintype D] {T : Picture D E} {p : Price ℚ X}

variable [Fintype E]
open scoped Pointwise

open Templates Paper
variable [Fintype X] {s r m H L : ℕ}

abbrev Key (X D E : Type) (q : ℕ) :=
  (D → X × X) × (E → X × X) × (D → Fin q) × (E → Fin q)

omit [Fintype X] [Fintype E] in
lemma Room.key (r : T.Room q s) (B : Ball X D E) :
    ∃ z : Key X D E q, z.1=B.pair ∧ z.2.1=B.link ∧
      (∀ i, (z.2.2.1 i).val=T.target i) ∧ (∀ i, (z.2.2.2 i).val=T.links i) := by
  have d (i : D) : T.target i < q := by
    have a : T.target i + 3 ≤ q := r.large (.inl i)
    omega
  have e (i : E) : T.links i < q := by
    have a : T.links i + 3 ≤ q := r.large (.inr i)
    omega
  exact ⟨⟨B.pair,B.link,fun i => ⟨_,d i⟩,fun i => ⟨_,e i⟩⟩,rfl,rfl,fun _ => rfl,fun _ => rfl⟩

omit [Fintype E] in
lemma Expands.change {A : Ball X D E}
    (f : T.Expands B q s m L H ρ) (a : B.pair = A.pair) (b : B.link = A.link) :
    T.Expands A q s m L H ρ := by
  unfold Expands ports options edge supply pair at *
  rwa [a,b] at f

def Offers (X D E : Type) [Fintype X] [Fintype D] [Fintype E]
    (h q s m L H : ℕ) (ρ : ℝ) := ∀ (B : Ball X D E) (T : Picture D E),
  T.Room q s → T.Failed B h → T.Expands B q s m L H ρ

theorem fixed [Nontrivial X] (h q s : ℕ) (pos : 0 < ρ) (small : ρ ≤ 1) (L H : ℕ) :
    ∀ᶠ m : ℕ in atTop, Offers X D E h q s m L H ρ := by
  let names (z : Key X D E q) : Picture D E :=
    ⟨fun i => (z.2.2.1 i).val,fun i => (z.2.2.2 i).val⟩
  have one (z : Key X D E q) : ∀ᶠ m : ℕ in atTop,
      ∀ B : Ball X D E, z.1 = B.pair → z.2.1 = B.link →
      (names z).Room q s → (names z).Failed B h → (names z).Expands B q s m L H ρ := by
    by_cases g : ∃ B : Ball X D E, z.1=B.pair ∧ z.2.1=B.link ∧
        (names z).Room q s ∧ (names z).Failed B h
    · obtain ⟨B,d,e,r,f⟩ := g
      filter_upwards [template f r pos small L H] with m a A d' e' _ _
      exact a.change (d.symm.trans d') (e.symm.trans e')
    exact Eventually.of_forall fun _ B d e r f => (g ⟨B,d,e,r,f⟩).elim
  filter_upwards [eventually_all.mpr one] with m e B T room f
  obtain ⟨z,a,b,c,d⟩ := room.key B
  have j : names z = T := by
    unfold names
    rw [funext c,funext d]
  simpa only [j] using e z B a b (j.symm ▸ room) (j.symm ▸ f)

end Picture
end Motif

end AtgCheck.TagRoute
