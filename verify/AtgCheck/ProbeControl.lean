import AtgCheck.ProbeNest

/-! One greedy split and both independent endpoint allocations. The outer lists and the old recursive network are fixed at compile time. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

variable {G B Y R S J L H : Type} {n N D K W q : ℕ}

namespace Ribbon

def quota (D : ℕ) := 4 * D^8
def space (D : ℕ) := D^9
abbrev Pad (D : ℕ) := Fin D × Fin (quota D)

lemma volume (D : ℕ) : D * quota D = 4 * space D := by unfold quota space;ring

lemma width (D : ℕ) : Fintype.card (Pad D) = 4 * space D := by
  simp only [Pad,Fintype.card_prod,Fintype.card_fin,volume]

def front (D : ℕ) : Fin (space D) ↪ Pad D :=
  (Fin.castLEEmb (show space D ≤ D * quota D by rw [volume];omega)).trans
    finProdFinEquiv.symm.toEmbedding

def swap (G J : Type) (D : ℕ) : (G × Fin D) × (J × Fin (quota D)) ≃ (G × J) × Pad D where
  toFun t := ((t.1.1,t.2.1),(t.1.2,t.2.2))
  invFun t := ((t.1.1,t.2.1),(t.1.2,t.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def partition (G : Type) (e : I ≃ J × Fin (space D)) :
    G × I ≃ (G × J) × Fin (space D) :=
  ((Equiv.refl G).prodCongr e).trans (Equiv.prodAssoc _ _ _).symm

def initial (G : Type) (e : I ≃ J × Fin (space D)) : G × I ↪ (G × J) × Pad D where
  toFun y := ((partition G e y).1,front D (partition G e y).2)
  inj' := by
    intro x y h
    exact (partition G e).injective (Prod.ext (congrArg (Prod.fst (β:=Pad D)) h)
      ((front D).injective (congrArg Prod.snd h)))

def Strategy (D : ℕ) := ∀ n : ℕ, (Fin n → Fin (space D)) →
  (Fin n → Fin (space D)) → Colors.Pick (Fin n) D

def ordinary (D : ℕ) [NeZero D] : Strategy D := fun _ _ _ => Colors.first _ _

def Control (F : Ribbon (G × I)) (N : ℕ) :=
  ∀ {n : ℕ} {f g : Fin n → G × I}, Function.Injective f → Function.Injective g →
    (∀ i, (f i).1 = (g i).1) → F.Trip f g N

theorem universal {F : Ribbon (G × I)} (t : F.Control N) : F.Universal N :=
  fun a b e => ⟨t a b e⟩

variable [NeZero D] [Fintype G] [Fintype J]

def lift (F : Ribbon ((G × Fin D) × J × Fin (quota D)))
    (e : I ≃ J × Fin (space D)) (pos : 0 < N)
    (p : Strategy D) (t : F.Control N) :
    (F.wrap (initial G e) (swap G J D)).Control (N+2) := by
  intro n f g a b eq
  let u := partition G e ∘ f
  let v := partition G e ∘ g
  let c := p n (Prod.snd ∘ u) (Prod.snd ∘ v)
  have k : 0 < quota D := by have := NeZero.pos D;unfold quota;positivity
  have hf : Function.Injective u := (partition G e).injective.comp a
  have hg : Function.Injective v := (partition G e).injective.comp b
  have h := Colors.paid (volume D) k (Colors.load hf) (Colors.load hg) c
  let x := (swap G J D).symm ∘ Colors.place _ _ h.1
  let y := (swap G J D).symm ∘ Colors.place _ _ h.2
  have hx : Function.Injective x := (swap G J D).symm.injective.comp Colors.distinct
  have hy : Function.Injective y := (swap G J D).symm.injective.comp Colors.distinct
  have d : ∀ i, (x i).1 = (y i).1 := fun i => Prod.ext (eq i) rfl
  exact F.nest _ _ pos (t hx hy d) a b hx hy (fun _ => rfl) (fun _ => rfl)

end Ribbon

end AtgCheck.Probe
