import AtgCheck.TagRouteSchedule

/-! Uniform format counts in induced core balls. Reversing core paths bounds the number of roots that watch one physical site, including after a probe is installed. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Neighborhood
variable [Fintype X] [Fintype I] {A : Network X I} {q : I → Atom}
  {M : ℝ} {r d : ℕ}

def width (d r : ℕ) :=
  let v := (d+1)^r
  v + (v*v + v*v) + v*(v*Fintype.card Kind)

omit [Fintype I] in
lemma basic (u : A.bounded d) (x : X) (r : ℕ) :
    Fintype.card (A.Sites x r) ≤ (d+1)^r := by
  rw [Fintype.card_subtype]
  exact Network.cardinal u _ _

omit [Fintype I] in
lemma span (u : A.bounded d) (x : X) (r : ℕ) :
    (A.around x r).card ≤ width d r := by
  unfold width
  exact (Network.cardinal u x r).trans (by dsimp;omega)

omit [Fintype I] in
lemma overlap (u : A.bounded d) (x : X) (r : ℕ) :
    (Harvest.watch (fun y => A.around y r) x).card ≤ width d r := by
  refine (card_le_card ?_).trans (span u x r)
  intro y e
  exact mem_filter.mpr ⟨mem_univ _,Network.Reach.reverse (mem_filter.mp (mem_filter.mp e).2).2⟩

lemma pairs (u : A.bounded d) (e : Function.Injective A.pair) (x : X) (r : ℕ) :
    Fintype.card (A.Demands x r) ≤ width d r := by
  let Y := A.Sites x r
  let f : A.Demands x r → (Y×Y) ⊕ (Y×Y) :=
    Sum.elim (fun i => .inl (⟨(A.pair i.val).1,i.property.1⟩,
      ⟨(A.pair i.val).2,i.property.2⟩)) (fun j => .inr j.val)
  have h : Function.Injective f := by
    rintro (i|j) (a|b) g
    · obtain z := Sum.inl.inj g
      exact congrArg Sum.inl (Subtype.ext (e (congrArg
        (fun t : Y × Y => (t.1.val,t.2.val)) z)))
    · cases g
    · cases g
    exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj g))
  have b := Nat.mul_le_mul (basic u x r) (basic u x r)
  refine (Fintype.card_le_of_injective f h).trans ?_
  rw [Fintype.card_sum,Fintype.card_prod]
  unfold width
  dsimp [Y]
  omega

omit [Fintype I] in
lemma links (u : A.bounded d) (x : X) (r : ℕ) (extra : X → X → Prop) :
    Fintype.card (A.Links x r extra) ≤ width d r := by
  refine (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans ?_
  rw [Fintype.card_prod,Fintype.card_prod]
  exact (Nat.mul_le_mul (basic u x r)
    (Nat.mul_le_mul_right _ (basic u x r))).trans (Nat.le_add_left ..)

lemma touches (x : X) (r : ℕ) (extra : X → X → Prop) (m : 0 ≤ M)
    {i : I} (e : (A.scope x r extra M m).watches i) :
    (A.pair i).1 ∈ A.around x r := by
  obtain ⟨j,g⟩ := e
  rcases j with j|j
  · have a : j.val = i := Sum.inl.inj g
    rw [← a]
    exact mem_filter.mpr ⟨mem_univ _,j.property.1⟩
  cases g

end Neighborhood

end AtgCheck.TagRoute
