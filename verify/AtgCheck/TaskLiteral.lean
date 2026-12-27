import AtgCheck.TaskTree

/-! Literal rows use the leading bit as the high bit of the address.
A segment at offset p can be passed straight to the next gate. -/
namespace AtgCheck.Tasks.Truth

lemma addr_acc (x : Bits) (a : ℕ) :
    x.foldl (fun n b => 2*n+b.toNat) a = a * 2^x.length + address x := by
  induction x generalizing a with
  | nil => simp [address]
  | cons b xs ih =>
    unfold address at *
    rw [List.foldl_cons,List.foldl_cons,ih,mul_zero,zero_add,ih b.toNat]
    simp only [List.length_cons,pow_succ]
    ring

lemma addr_cons (b : Bool) (xs : Bits) :
    address (b::xs) = b.toNat * 2^xs.length + address xs := by
  unfold address
  rw [List.foldl_cons,mul_zero,zero_add]
  exact addr_acc _ _

lemma addr_lt (xs : Bits) : address xs < 2^xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    rw [addr_cons,List.length_cons,pow_succ]
    cases b <;> simp <;> omega

lemma consecutive (xs : Bits) {n : ℕ} (h : xs.length = n) :
    (List.range n).map (fun i => xs.getD i false) = xs := by
  subst n
  apply List.ext_getElem <;> simp [List.getD]
  intro i hi
  rw [List.getElem?_eq_getElem hi]
  rfl

def arg (start length : ℕ) : Slice := ((false,false), start, length, 0)
def bound : Slice := ((false,true), 0, 1, 0)
def active : Slice := ((true,true), 0, 1, 0)

lemma route_arg (xs : Bits) (b : ℕ) {n : ℕ} (h : xs.length = n) :
    route xs b (arg 0 n) = xs := by
  simpa [route,arg] using consecutive xs h

lemma route_tail (e x : Bool) (xs : Bits) (b : ℕ) {n : ℕ} (h : xs.length = n) :
    route (e::x::xs) b (arg 2 n) = xs := by
  simpa [route,arg, Nat.add_comm, List.getD] using consecutive xs h

def literal (n : ℕ) (f : ℕ → Digit) : Leaf :=
  ⟨n, 1, ⟨List.replicate n 0, by simp⟩, true, ⟨(List.range (2^n)).map f, by simp⟩⟩

lemma literal_input {n : ℕ} (f : ℕ → Digit) (xs : Bits) (h : xs.length = n) :
    Leaf.input (literal n f) xs 0 = xs := by
  unfold Leaf.input
  trans (List.range n).map (fun i => xs.getD i false)
  · apply List.map_congr_left
    intro i hi
    simp [literal,List.getD]
  · exact consecutive xs h

lemma literal_eval {n : ℕ} (f : ℕ → Digit) (xs : Bits) (h : xs.length = n) :
    (bottom n (literal n f)).eval xs = numeral (f (address xs)) := by
  have lt : address xs < 2^n := h ▸ addr_lt xs
  change numeral (((List.range (2^n)).map f).getD
    (0*2^n + address (Leaf.input (literal n f) xs 0)) none) * 1 = _
  rw [literal_input f xs h]
  simp [List.getD,lt]

lemma low {z : ℤ} (h : unit z) : Planes.signed z 0 = z := by
  unfold unit at h
  have cases : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  rcases cases with rfl|rfl|rfl <;> decide

end AtgCheck.Tasks.Truth
