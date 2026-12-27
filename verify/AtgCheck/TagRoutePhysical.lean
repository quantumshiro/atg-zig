import AtgCheck.TagRouteFormat

/-! Physical site bounds in the actual layered grid. Data and signed-move coordinates have distinct ordered endpoint pairs. Every positive-radius core ball contains a radial edge at its root. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Neighborhood
variable {C : Type} {P : Params} {M R : ℝ} {d : ℕ} (G : Grid C n N)
open AtgCheck.Probe.Grid

def labelBound (P : Params) (N : ℕ) :=
  (N:ℝ) + 2*P.M + (⌈√2*P.M⌉:ℤ) + 1

lemma bounds (P : Params) (N : ℕ) :
    1 ≤ labelBound P N ∧ 2*P.M ≤ labelBound P N ∧
    (N:ℝ) ≤ labelBound P N ∧ P.M+1 ≤ labelBound P N ∧
    (∀ c : Kind, c.cost P.M ≤ labelBound P N) := by
  have h := P.radius
  have c := Kind.nn h.le .diagonal
  rw [Kind.cost] at c
  unfold labelBound
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_⟩
  intro i
  cases i <;> rw [Kind.cost] <;> linarith

lemma box (P : Params) (x : Distances n N k) (h : Family.Box P.atom x)
    (i : Item n N k) : x i ≤ labelBound P N := by
  refine (h i).2.trans ?_
  cases i
  · exact (bounds P N).2.2.1
  exact (bounds P N).2.2.2.1

lemma injective (k : ℕ) : Function.Injective (G.network k).pair := by
  change Function.Injective (G.pairs (k:=k))
  rintro (i|⟨i,j⟩) (a|⟨a,b⟩) h <;> simp [Grid.pairs] at h
  · exact congrArg Sum.inl (G.first h.1)
  exact congrArg Sum.inr (Prod.ext (G.inputs h.1) h.2.2)

lemma inside [NeZero k] (x : Site C k) (l : ℕ) :
    Nontrivial ((G.network k).Sites x (Grid.radius N l)) := by
  obtain ⟨v,f,e⟩ : ∃ v : Site C k, (G.network k).Near x v ∧ x ≠ v := by
    rcases x with ⟨u,_|i⟩
    · exact ⟨(u,some (true,0)),⟨.radial, .inl ⟨rfl,rfl,by simp⟩⟩,by simp⟩
    exact ⟨(u,none),⟨.radial,.inr ⟨rfl,rfl,by simp⟩⟩,by simp⟩
  have h := ((G.network k).root x 0).more f
  have d : 1 ≤ Grid.radius N l := by rw [Grid.radius]; omega
  exact ⟨⟨⟨x,(G.network k).root _ _⟩,⟨v,h.mono d⟩,fun c => e (congrArg Subtype.val c)⟩⟩

variable [Fintype C]

lemma local_bounds [NeZero k] (P : Params) (u : (G.network k).bounded d)
    (x : Site C k) (l : ℕ) (f : Site C k → Site C k → Prop) :
    Rules.Local ((G.network k).scope x (Grid.radius N l) f P.M P.radius.le)
      P.atom (width d (Grid.radius N l)) (labelBound P N) := by
  refine ⟨inside G x l,?_,pairs u (injective G _) _ _,links u _ _ _,
    fun _ => (bounds P N).2.2.2.2 _,?_⟩
  · have h := basic u x (Grid.radius N l)
    refine h.trans ?_
    unfold width
    dsimp
    omega
  intro z h i
  rcases i with i|i
  · exact ⟨(h i.val).1,box P z h i.val⟩
  exact ⟨mul_nonneg (by norm_num) P.radius.le,(bounds P N).2.1⟩

end Neighborhood

end AtgCheck.TagRoute
