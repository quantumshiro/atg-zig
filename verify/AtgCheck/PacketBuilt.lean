import AtgCheck.PacketAddress

/-! Construction of the uniform task verifier from typed task ports.
Only contents depend on a message assignment. The lengths, ranks,
read addresses and clock counts are independent of those bits. -/
noncomputable section
namespace AtgCheck.Packets
open Tasks Tasks.Panel Finset
open scoped Classical

def header (ns : List Node) := (Code.seq node).put ns
theorem key_width (k : Key) :
    (key.put k).length = (header k.1).length + inputs k.1 := by
  have copy (bs : List Bool) : bs.flatMap Code.bit.put = bs := by
    induction bs <;> simp_all [Code.bit]
  change ((header k.1) ++ k.2.val.flatMap Code.bit.put).length = _
  rw [copy,List.length_append,k.2.property]

variable (b : Block)
def index (w : b.Wire) : Order b.P b.T where
  rank p := (Fintype.equivFin b.P p).val
  distinct _ _ h := (Fintype.equivFin b.P).injective (Fin.ext h)
  owner := b.ports.owner
  list p := key.put (b.ports.packet b.input w p)

def recordSize (p : b.P) := (header (b.ports.nodes p)).length+inputs (b.ports.nodes p)+2
def load (t : b.T) := ∑ p with b.ports.owner p=t, recordSize b p

theorem same_weight (w : b.Wire) (p : b.P) : (index b w).weight p = recordSize b p := by
  change (key.put _).length+2 = _
  rw [key_width]
  rfl

theorem same_size (w : b.Wire) (t : b.T) : (index b w).volume t = load b t := by
  unfold Order.volume
  exact sum_congr rfl fun p _ => same_weight b w p

theorem same_start (w w' : b.Wire) (p : b.P) : (index b w).atKey p = (index b w').atKey p := by
  unfold Order.atKey
  refine sum_congr rfl fun j _ => ?_
  rw [same_weight,same_weight]

variable {b} {z : b.T → ℕ}

/-- The public choice of the packet exponent may vary by worker. -/
def Fits (b : Block) (z : b.T → ℕ) :=
  ∀ p, recordSize b p ≤ 2^z (b.ports.owner p)

def make (h : Fits b z) (w : b.Wire) : Program b w where
  tape t := storage (load b t) ((index b w).tape t)
    (height (2*load b t) (z t)) (z t)
  start p := load b (b.ports.owner p) + (index b w).atKey p
  wired p := by
    let s := index b w
    let t := b.ports.owner p
    have sz : s.atKey p + s.weight p ≤ load b t :=
      (s.fits p).trans_eq (same_size b w t)
    have cap : 2*load b t ≤ 2^(height (2*load b t) (z t)+z t) := by
      rw [add_comm,pow_add]
      exact (volume ..).1
    refine ⟨?_,?_⟩
    · change s.weight p ≤ 2^z t
      exact (same_weight b w p).trans_le (h p)
    intro i
    change Fin (s.list p).length at i
    have small : s.atKey p+(i.val+1) < load b t := by
      unfold Order.weight at sz
      omega
    change (storage _ _ _ _).Source (load b t+s.atKey p+(i.val+1)) ((s.list p).get i)
    rw [add_assoc,← s.tape_at p i]
    exact writeRead _ cap small

theorem complete (h : Fits b z) :
    (∑ x : Paths (make h), (make h x.1).score x.2) = b.signed ∧
    (∑ x : Paths (make h), |(make h x.1).score x.2|) = b.paths :=
  preserve (make h)

end AtgCheck.Packets
