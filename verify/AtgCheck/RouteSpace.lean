import AtgCheck.RouteFinite

/-! Select mixed radices from arbitrary controller label sets and
finite cyclic follower groups. The numbering is low digit first,
and the induced translation is ordinary addition in Fin d. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open Radix Event AtgCheck.Circuit
variable {K A V : Type}

namespace Radix
variable {D : Radix} {d : ℕ}

def index (h : D.order = d) : D.Label ≃ Fin d :=
  (Equiv.prodComm _ _).trans (finProdFinEquiv.trans (finCongr ((Nat.mul_comm _ _).trans h)))

lemma index_value (h : D.order = d) (x : D.Label) : integer (index h x) = value x := by
  change (↑(x.1.val + D.u*x.2.val) : ℤ) = _
  simp [value,integer]

theorem addition (h : D.order = d) (x a : D.Label) :
    index h (translation a x) = index h x + index h a := by
  apply Radix.eq
  rw [index_value,cyclic,← index_value h x,← index_value h a,h]
  rw [Fin.add_def]
  simp [integer]

lemma index_zero (h : D.order = d) :
    (index h D.unshifted).val = 0 := by rfl

end Radix

structure Space (J K : Type) where
  controller : Bool → Type
  [finite : ∀ i, Fintype (controller i)]
  [nonempty : ∀ i, Nonempty (controller i)]
  order : J → ℕ
  pos : ∀ i, 0 < order i
  group : J → Bool
  μ : K → controller true → ∀ i, Fin (order i)
  ν : K → (∀ i, controller i) → ∀ i, Fin (order i)

attribute [instance] Space.finite Space.nonempty

namespace Space
variable (S : Space J K)

abbrev Controls := ∀ i, S.controller i
abbrev Followers := ∀ i, Fin (S.order i)
abbrev Store (A : Type) := S.Controls × S.Followers × K × A
instance nonempty_scalar (i : J) : Nonempty (Fin (S.order i)) := ⟨⟨0,S.pos i⟩⟩

structure Smooth (P : ℕ) : Prop where
  control : ∀ i, Radix.Smooth P (Fintype.card (S.controller i))
  follow : ∀ i, Radix.Smooth P (S.order i)

structure Pick (S : Space J K) where
  C : Bool → Radix
  F : J → Radix
  ctrl : ∀ i, (C i).order = Fintype.card (S.controller i)
  follower : ∀ i, (F i).order = S.order i

namespace Pick
variable {S} (p : Pick S)

def control (i : Bool) : (p.C i).Label ≃ S.controller i :=
  (index (p.ctrl i)).trans (Fintype.equivFin _).symm

def follow (i : J) : (p.F i).Label ≃ Fin (S.order i) := index (p.follower i)

def bank : Bank J K where
  controller := p.C
  follower := p.F
  group := S.group
  μ k c i := (p.follow i).symm (S.μ k (p.control true c) i)
  ν k c i := (p.follow i).symm (S.ν k (fun b => p.control b (c b)) i)

def controls : p.bank.Controls ≃ S.Controls := Equiv.piCongrRight p.control
def followers : p.bank.Followers ≃ S.Followers := Equiv.piCongrRight p.follow
def store (A : Type) : p.bank.Store A ≃ S.Store A :=
  p.controls.prodCongr (p.followers.prodCongr (Equiv.refl _))

def Good (P L : ℕ) : Prop :=
  (∀ i, Chosen P L (p.C i)) ∧ ∀ i, Chosen P L (p.F i)

end Pick

theorem choose {P L : ℕ} (hp : 0 < P) (hl : 0 < L) (smooth : S.Smooth P) :
    ∃ p : Pick S, p.Good P L := by
  choose C card good using fun i => Radix.choose hp Fintype.card_pos hl (smooth.control i)
  choose F size enough using fun i => Radix.choose hp (S.pos i) hl (smooth.follow i)
  exact ⟨⟨C,F,card,size⟩,good,enough⟩

end Space
end AtgCheck.Route
