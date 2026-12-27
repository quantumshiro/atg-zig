import AtgCheck.TagRouteCanonical

/-! Least-significant-digit passes on real records. A slot outside the current embedding receives the largest key and canonical padding. -/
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

namespace Iteration
variable (p : 0 < q) (t : 0 < b) (s : 0 < r) (key : Fin n → ℕ)

def digit (j : ℕ) (i : Fin n) : Fin r :=
  ⟨(key i / r^j)%r,Nat.mod_lt _ s⟩

def data (j : ℕ) (x : Fin n ↪ Fin L) :=
  Function.extend x (fun i => (digit s key j i).castSucc) (fun _ => Fin.last r)

def move (j : ℕ) (x : Fin n ↪ Fin L) :=
  x.trans (Block.place (data s key j x) (Fin.last r) p t)

lemma occupied (j : ℕ) (x : Fin n ↪ Fin L) (i : Fin n) :
    data s key j x (x i) = (digit s key j i).castSucc :=
  x.injective.extend_apply _ _ _

lemma first {i e : Fin n} (j : ℕ) (x : Fin n ↪ Fin L)
    (a : digit s key j i < digit s key j e) :
    move p t s key j x i < move p t s key j x e := by
  exact Block.orderBy (data s key j x) (Fin.last r) p t (i:=x i) (j:=x e) (by
    rw [occupied,occupied]
    exact a)

lemma stable {i e : Fin n} (j : ℕ) (x : Fin n ↪ Fin L)
    (a : digit s key j i = digit s key j e) (u : x i < x e) :
    move p t s key j x i < move p t s key j x e := by
  exact Block.ties (data s key j x) (Fin.last r) p t (i:=x i) (j:=x e)
    (by rw [occupied,occupied,a]) u

def length (q b r n : ℕ) : ℕ → ℕ
  | 0 => n
  | j+1 => Block.packets (length q b r n j) q (r+1) b*b

def index : ∀ j : ℕ, Fin n ↪ Fin (length q b r n j)
  | 0 => Function.Embedding.refl _
  | j+1 => move p t s key j (index j)

end Iteration
end Radix

end AtgCheck.TagRoute
