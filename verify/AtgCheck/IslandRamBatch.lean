import AtgCheck.IslandRamEnlarge

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! Uniform shape for any finite table of cells and descriptors.
The cell index and its open pin word select only the initial image.
Program counter, clock and evidence shapes are shared. -/

structure Batch (I : Type) (n k : ℕ) where
  family : I → Collection n
  ports : ∀ i, (family i).Ports k

namespace Batch
variable {I : Type} [Fintype I] {n k b : ℕ} (u : Batch I n k)

structure Fits (b : ℕ) : Prop where
  width : 5 ≤ b
  data : ∀ i, (u.family i).space k b ≤ 2^b

def width := max 5 (Nat.clog 2 (univ.sup fun i => Region.reserve (u.family i).all k))

theorem sufficient (h : u.width ≤ b) : u.Fits b := by
  obtain ⟨l,r⟩ := max_le_iff.mp h
  refine ⟨l,fun i => Region.fits _ _ _ ?_⟩
  exact (le_sup (f:=fun j => Region.reserve (u.family j).all k) (mem_univ i)).trans
    ((Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide) r))

theorem enough : u.Fits u.width := u.sufficient le_rfl

namespace Fits
variable {u} (h : u.Fits b)

omit [Fintype I] in
include h in
theorem pos : 0<b := Nat.lt_of_lt_of_le (by decide : 0 < 5) h.width

def steps := (univ.sup fun i => (u.family i).cost h.pos (u.ports i))+1

theorem bound (i : I) : (u.family i).cost h.pos (u.ports i) < h.steps :=
  Nat.lt_succ_of_le (le_sup (f:=fun j => (u.family j).cost h.pos (u.ports j)) (mem_univ i))

def staging (i : I) (x : Fin k → Bool) :=
  (u.family i).link h.pos (u.ports i) h.steps x

def code := univ.sup fun i => (h.staging i (fun _ => false)).code.length
def dataWords := univ.sup fun i => (h.staging i (fun _ => false)).size

def link (p : I × (Fin k → Bool)) : Link b h.steps :=
  (h.staging p.1 p.2).extend h.code h.dataWords

theorem size (i : I) (x : Fin k → Bool) :
    (h.link (i,x)).code.length = h.code ∧ (h.link (i,x)).size = h.dataWords := by
  apply Link.padded
  · exact le_sup (f:=fun j => (h.staging j (fun _ => false)).code.length) (mem_univ i)
  · exact le_sup (f:=fun j => (h.staging j (fun _ => false)).size) (mem_univ i)

theorem constants (i : I) (x y : Fin k → Bool) :
    (h.link (i,x)).code = (h.link (i,y)).code ∧
    ∀ j, Contiguous.count b k ≤ j → (h.link (i,x)).data j = (h.link (i,y)).data j :=
  ⟨rfl,((u.family i).common (steps:=h.steps) h.pos (u.ports i) x y).2.2⟩

def cpu := Shape.assemble h.link

theorem checked (i : I) (x : Fin k → Bool) : h.cpu.Fits (h.link (i,x)) :=
  Shape.compiled h.link (i,x)

def score (i : I) (x : Fin k → Bool) := (h.checked i x).score

theorem evaluate (i : I) (x : Fin k → Bool) :
    (∑ g, h.score i x g) = ((u.family i).feed (u.ports i) x).signed ∧
    (∑ g, |h.score i x g|) = ((u.family i).feed (u.ports i) x).count :=
  Collection.padded h.pos (h.checked i x) (h.data i) (h.bound i)

theorem exact (i : I) (x : Fin k → Bool) (a : Region.Agrees (u.ports i) x) :
    (∑ g, h.score i x g) = (u.family i).signed ∧
    (∑ g, |h.score i x g|) = (u.family i).count :=
  Collection.padded_exact h.pos (h.checked i x) (h.data i) (h.bound i) a

end Fits
end Batch
end AtgCheck.IslandRam
