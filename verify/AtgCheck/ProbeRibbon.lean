import AtgCheck.ProbePaths
import AtgCheck.ProbeOffsets

/-! A subdivision has fixed input and output slots, grouped by width. An external label counts as an output on entry and as an input on exit. A cable is injective on each side. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

variable {G B Y R S J L H : Type} {n N D K W q : ℕ}

structure Ribbon (Y : Type) where
  Group : Type
  finite : Fintype Group
  size : Group → ℕ
  Place : Type
  index : Place ≃ Slot size
  Cable : Type
  source : Cable → Y ⊕ Place
  target : Cable → Y ⊕ Place
  starts : Function.Injective source
  ends : Function.Injective target

attribute [instance] Ribbon.finite

namespace Ribbon

def bus (F : Ribbon Y) := ∑ g, F.size g
def Balanced (F : Ribbon Y) (l u : ℕ) := ∀ g, l ≤ F.size g ∧ F.size g ≤ u
def block (F : Ribbon Y) (x : F.Place) := (F.index x).1
def wire (F : Ribbon Y) (x y : Y ⊕ F.Place) :=
  ∃ c, F.source c = x ∧ F.target c = y

structure Trip (F : Ribbon Y) (f g : R → Y) (N : ℕ) where
  entry : R × Fin N → F.Place
  leave : R × Fin N → F.Place
  start_unique : Function.Injective entry
  end_unique : Function.Injective leave
  same i : F.block (entry i) = F.block (leave i)
  first i (j : Fin N) : j.val = 0 → F.wire (.inl (f i)) (.inr (entry (i,j)))
  middle i (j k : Fin N) : j.val+1=k.val → F.wire (.inr (leave (i,j))) (.inr (entry (i,k)))
  last i (j : Fin N) : j.val+1=N → F.wire (.inr (leave (i,j))) (.inl (g i))

def Universal (F : Ribbon (G × I)) (N : ℕ) :=
  ∀ {n : ℕ} {f g : Fin n → G × I}, Function.Injective f → Function.Injective g →
    (∀ i, (f i).1 = (g i).1) → Nonempty (F.Trip f g N)

def stage (G I : Type) [Fintype G] [Fintype I] : Ribbon (G × I) where
  Group := G
  finite := inferInstance
  size _ := Fintype.card I
  Place := G × I
  index := ((Equiv.refl G).prodCongr (Fintype.equivFin I)).trans
    (Equiv.sigmaEquivProd G _).symm
  Cable := G × I ⊕ G × I
  source := id
  target := Equiv.sumComm _ _
  starts := Function.injective_id
  ends := (Equiv.sumComm _ _).injective

lemma stage_bus (G I : Type) [Fintype G] [Fintype I] :
    (stage G I).bus = Fintype.card (G × I) := by
  simp [bus,stage]
  exact Or.inl rfl

theorem one (G I : Type) [Fintype G] [Fintype I] : (stage G I).Universal 1 := by
  intro n f g a b e
  refine ⟨⟨fun x => f x.1,fun x => g x.1,?_,?_,fun i => e i.1,
    fun i _ _ => ⟨.inl (f i),rfl,rfl⟩,?_,fun i _ _ => ⟨.inr (g i),rfl,rfl⟩⟩⟩
  · exact fun _ _ h => Prod.ext (a h) (Subsingleton.elim ..)
  · exact fun _ _ h => Prod.ext (b h) (Subsingleton.elim ..)
  · intro i j k h
    omega

def convert (F : Ribbon Y) (e : Y ≃ Fin n) : Y ⊕ F.Place ≃ Port n F.size :=
  e.sumCongr F.index

def harness (F : Ribbon Y) (e : Y ≃ Fin n) : Harness n F.size where
  wire x y := ∃ c, F.convert e (F.source c) = x ∧ F.convert e (F.target c) = y
  outgoing := by
    rintro x y z ⟨c,rfl,rfl⟩ ⟨d,h,rfl⟩
    rw [F.starts ((F.convert e).injective h)]
  incoming := by
    rintro x y z ⟨c,rfl,rfl⟩ ⟨d,rfl,h⟩
    rw [F.ends ((F.convert e).injective h)]

lemma apply_wire {F : Ribbon Y} (e : Y ≃ Fin n) {a b}
    (h : F.wire a b) : (F.harness e).wire (F.convert e a) (F.convert e b) := by
  obtain ⟨c,rfl,rfl⟩ := h
  exact ⟨c,rfl,rfl⟩

def Trip.positions {F : Ribbon Y} {f g : R → Y} (t : F.Trip f g N) :
    Positions (R × Fin N) F.Group F.size where
  src := F.index ∘ t.entry
  dst := F.index ∘ t.leave
  src_inj := F.index.injective.comp t.start_unique
  dst_inj := F.index.injective.comp t.end_unique
  same := t.same

theorem realize [NeZero N] {F : Ribbon (Unit × I)} (u : F.Universal N)
    (e : Unit × I ≃ Fin n) (τ : Equiv.Perm (Fin n)) :
    ∃ p, Express (N:=N) (F.harness e) p τ := by
  obtain ⟨t⟩ := u e.symm.injective (e.symm.injective.comp τ.injective)
    (fun _ => Subsingleton.elim ..)
  refine ⟨t.positions,?_,?_,?_⟩
  · intro i
    simpa [convert,Trip.positions] using apply_wire e (t.first i 0 rfl)
  · exact fun i u v h => apply_wire e (t.middle i u v h)
  · intro i j h
    simpa [convert,Trip.positions] using apply_wire e (t.last i j h)

end Ribbon

end AtgCheck.Probe
