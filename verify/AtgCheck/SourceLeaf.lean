import AtgCheck.TaskLiteral
import AtgCheck.IslandRamWords

/-! A leaf for the first level of the §10 compiler. Its input list
starts with the open fields. A permutation restores the original leg
order and an independent XOR displacement applies to each low lane. -/
noncomputable section
namespace AtgCheck.Source
open Tasks Finset
open scoped Classical

theorem binary (xs : Bits) : address xs = IslandRam.Word.binary xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => rw [Truth.addr_cons,ih,IslandRam.Word.binary]

variable {n l : ℕ}
def read (i : ℕ) (j : Fin n) := i.testBit (n-1-j.val)

theorem decode (g : Fin n → Bool) : read (address (List.ofFn g)) = g := by
  rw [binary]
  exact funext (IslandRam.Word.read g)

structure Row (n l : ℕ) where
  order : Equiv.Perm (Fin n)
  shift : Fin n → Lanes l
  uniform : Bool
  digit : ℕ → (Fin n → Bool) → Digit

namespace Row
variable (r : Row n l)

def line (j : ℕ) := if r.uniform then 0 else j

def encode (k : ℕ) := r.digit (k / 2^n)
  (fun i => read (k % 2^n) (r.order.symm i))

def size := 2^n * (if r.uniform then 1 else 2^l)

def leaf : Leaf :=
  ⟨n,2^l,⟨List.ofFn (fun i => (r.shift (r.order i)).val),List.length_ofFn⟩,r.uniform,
    ⟨(List.range r.size).map r.encode,by simp [size]⟩⟩

def column (f : Fin n → Lanes l → Bool) (j : Lanes l) (i : Fin n) :=
  f i (flip (r.shift i) j)

def represents (xs : Bits) (f : Fin n → Lanes l → Bool) :=
  ∀ (i : Fin n) (j : Lanes l), xs.getD (i.val * 2^l + j.val) false = f (r.order i) j

theorem arguments {xs : Bits} {f : Fin n → Lanes l → Bool} (h : r.represents xs f)
    (j : Lanes l) :
    Leaf.input r.leaf xs j.val = List.ofFn (fun i => r.column f j (r.order i)) := by
  apply List.ext_getElem
  · simp [Leaf.input,leaf]
  intro i hi _
  have a : i<n := by simpa [Leaf.input,leaf] using hi
  let v : Fin n := ⟨i,a⟩
  simpa [Leaf.input,leaf,List.getD,column,Tasks.flip,v,a] using h v (flip (r.shift (r.order v)) j)

theorem encoded (k : ℕ) (f : Fin n → Bool) :
    r.encode (k * 2^n + address (List.ofFn (fun i => f (r.order i)))) = r.digit k f := by
  let v := List.ofFn (fun i => f (r.order i))
  have lt : address v < 2^n := by simpa [v] using Truth.addr_lt v
  change r.encode (k*2^n + address v) = _
  rw [encode, Nat.add_comm (k*2^n), Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt lt, zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lt]
  simp [v,decode]

theorem score {xs : Bits} {f : Fin n → Lanes l → Bool} (h : r.represents xs f)
    (j : Lanes l) : Leaf.entry r.leaf xs j.val =
      numeral (r.digit (r.line j.val) (r.column f j)) := by
  let w := List.ofFn (fun i => r.column f j (r.order i))
  have lt : address w < 2^n := by simpa [w] using Truth.addr_lt w
  have small : r.line j.val < (if r.uniform then 1 else 2^l) := by
    unfold line
    split
    · exact Nat.zero_lt_one
    exact j.isLt
  have bound : r.line j.val * 2^n + address w < r.size :=
    (Nat.add_lt_add_left lt _).trans_le (by
      rw [← Nat.succ_mul,size,Nat.mul_comm (2^n)]
      exact Nat.mul_le_mul_right _ small)
  unfold Leaf.entry
  rw [r.arguments h j]
  change numeral (((List.range r.size).map r.encode).getD
    (r.line j.val * 2^n + address w) none) = _
  simp only [List.getD,List.getElem?_eq_getElem (by simpa using bound :
    r.line j.val * 2^n + address w < ((List.range r.size).map r.encode).length),
    List.getElem_map,List.getElem_range,Option.getD_some]
  exact congrArg numeral (r.encoded (r.line j.val) (r.column f j))

end Row
end AtgCheck.Source
