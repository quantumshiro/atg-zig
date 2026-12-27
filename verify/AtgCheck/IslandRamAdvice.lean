import AtgCheck.IslandRamFields

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! Dense addressing of the common finite dictionary. Each recipe
header selects a contiguous range. The final key bits select an entry.
The signed RAM uses 0 for rejection and 1 for a negative contribution. -/
namespace Advice
open Tasks

def digit (z : ℤ) : ℕ := if z=0 then 0 else if z<0 then 1 else 2
def score (i : ℕ) : ℤ := (if i=0 then 0 else 1) * (if i%2=1 then -1 else 1)

lemma correct {z : ℤ} (h : unit z) : score (digit z) = z := by
  unfold unit at h
  have : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  rcases this with rfl | rfl | rfl <;> decide

variable {n : ℕ}

def bits (i : Fin (2^n)) : Tasks.Code.Vec Bool n :=
  ⟨List.ofFn ((Word.rank n).symm i),List.length_ofFn⟩

def address (x : Tasks.Code.Vec Bool n) : Fin (2^n) :=
  ⟨Word.binary x.val,(Word.bound _).trans_eq (congrArg (2^·) x.property)⟩

lemma address_bits (i : Fin (2^n)) : address (bits i) = i :=
  (Word.rank n).apply_symm_apply i

lemma bits_address (x : Tasks.Code.Vec Bool n) : bits (address x) = x :=
  Subtype.ext (Word.inject ((bits (address x)).property.trans x.property.symm)
    (congrArg Fin.val (address_bits (address x))))

def project (keys : List Key) (ns : List Node) (i : Fin (2^(inputs ns))) : ℕ :=
  digit ((Trie.compile answer keys).scan (key.put ⟨ns, bits i⟩))

theorem signed {keys : List Key} {k : Key} (h : k ∈ keys) :
    score (project keys k.1 (address k.2)) = answer k := by
  rw [project,bits_address]
  exact (show score (digit ((Trie.compile answer keys).scan (key.put k))) = _ from
    by rw [Trie.query _ h];exact correct (answer_unit _))

structure Table where
  base : ℕ
  nodes : List Node
  keys : List Key

namespace Table
variable (d : Table)

def len := inputs d.nodes

def Resident (b slot : ℕ) (m : Mem) :=
  d.base+2^d.len ≤ 2^b ∧ d.base+2^d.len ≤ slot ∧
  ∀ i : Fin (2^d.len), m (d.base+i.val) = project d.keys d.nodes i

def install (m : Mem) : Mem := fun j =>
  if h : d.base ≤ j ∧ j < d.base+2^d.len then
    project d.keys d.nodes ⟨j-d.base,by change j-d.base < 2^d.len;omega⟩ else m j

theorem loaded {b slot : ℕ} {m : Mem}
    (small : d.base+2^d.len ≤ 2^b) (cap : d.base+2^d.len ≤ slot) :
    d.Resident b slot (d.install m) := by
  refine ⟨small,cap,fun i => ?_⟩
  have h : d.base ≤ d.base+i.val ∧ d.base+i.val < d.base+2^d.len := by omega
  rw [install,dif_pos h]
  exact congrArg (project d.keys d.nodes) (Fin.ext (Nat.add_sub_cancel_left _ _))

theorem before {m : Mem} {j : ℕ} (h : j < d.base) : d.install m j = m j := by
  rw [install,dif_neg (fun x => h.not_ge x.1)]

theorem after {m : Mem} {j : ℕ} (h : d.base+2^d.len ≤ j) : d.install m j = m j := by
  rw [install,dif_neg (fun x => h.not_gt x.2)]

theorem lookup {b slot : ℕ} {m : Mem} {s : State} (h : d.Resident b slot m)
    (stable : Stable slot m s) (x : Tasks.Code.Vec Bool d.len)
    (known : (⟨d.nodes,x⟩ : Key) ∈ d.keys) :
    score (s.mem (d.base + Word.binary x.val)) = answer ⟨d.nodes,x⟩ := by
  let y := address x
  have small : d.base + y.val < slot :=
    lt_of_lt_of_le (Nat.add_lt_add_left y.isLt _) h.2.1
  change score (s.mem (d.base+y.val)) = _
  rw [stable _ small.ne,h.2.2]
  exact signed (keys:=d.keys) (k:=⟨d.nodes,x⟩) known

end Table
end Advice
end AtgCheck.IslandRam
