import AtgCheck.IslandRamBatch

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! Canonical exterior layout when an upstream proof has not
identified a smaller shared set of logical pins. -/

namespace Collection
variable {k n : ℕ} (f : Collection n)

def join (h : f.slots ≤ k) : f.Ports k :=
  fun i j => .inl ((f.addr ⟨i,j⟩).castLE h)

def expanded (k : ℕ) (i : Fin k) :=
  if h : i.val < f.slots then f.input ⟨i.val,h⟩ else false

lemma agrees (h : f.slots ≤ k) :
    Region.Agrees (g:=f.all) (f.join h) (f.expanded k) := by
  intro i j
  let t := f.addr ⟨i,j⟩
  change f.expanded k (t.castLE h) = _
  rw [expanded,Fin.val_castLE,dif_pos t.isLt]
  exact f.wired i j

end Collection

namespace Batch
variable {I : Type} [Fintype I] {n : ℕ} (f : I → Collection n)

def pins := univ.sup fun i => (f i).slots

theorem small (i : I) : (f i).slots ≤ pins f :=
  le_sup (f:=fun j => (f j).slots) (mem_univ i)

def direct : Batch I n (pins f) := ⟨f,fun i => (f i).join (small f i)⟩
def entry := (direct f).enough.cpu.Guess

def score (i : I) := (direct f).enough.score i ((f i).expanded (pins f))

theorem execute (i : I) :
    (∑ g, score f i g) = (f i).signed ∧ (∑ g, |score f i g|) = (f i).count :=
  (direct f).enough.exact i _ ((f i).agrees (small f i))

end Batch
end AtgCheck.IslandRam
