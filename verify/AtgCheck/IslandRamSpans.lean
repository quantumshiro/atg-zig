import AtgCheck.IslandRamPacking

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! The compiler takes a maximal run in one source word. A shift
removes the low suffix. When the run starts below the top bit a
constant mask removes the high bits. -/
variable {b slot n t : ℕ} {m : Mem} {s : State}

def Stable (slot : ℕ) (m : Mem) : Inv := fun s => ∀ i, i ≠ slot → s.mem i = m i

lemma Stable.init (h : Has m s) : Stable slot m s := fun i _ => congrFun h i

lemma Stable.put (h : Stable slot m s) (v : ℕ) : Stable slot m (s.put v) := h

lemma Stable.write (h : Stable slot m s) : Stable slot m (s.update b (.store slot)) := by
  intro j ne
  change Function.update s.mem slot s.acc j = _
  rw [Function.update_of_ne ne,h j ne]

lemma room {x : ℕ} (h : x < 2^n) (k : n+t ≤ b) : x <<< t < 2^b := by
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) k)
  rw [Nat.shiftLeft_eq,pow_add]
  exact Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos _)

structure Span where
  source : ℕ
  right : ℕ
  bits : ℕ
  mask : ℕ

namespace Span
variable (p : Span)

def read (m : Mem) := (m p.source >>> p.right) % 2^p.bits

theorem bound (m : Mem) : p.read m < 2^p.bits := Nat.mod_lt _ (Nat.two_pow_pos _)

structure Valid (b slot : ℕ) (m : Mem) : Prop where
  fits : p.right+p.bits ≤ b
  distinct : p.source ≠ slot
  small : m p.source < 2^b
  trim : p.right+p.bits ≠ b → p.mask ≠ slot ∧ m p.mask = 2^p.bits - 1

theorem top (h : p.Valid b slot m) (k : p.right+p.bits = b) :
    m p.source >>> p.right = p.read m := by
  rw [read,Nat.mod_eq_of_lt]
  rw [Nat.shiftRight_eq_div_pow]
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  rw [mul_comm,←pow_add,k]
  exact h.small

def load : List Act := [.load p.source] ++ if p.right = 0 then [] else [.shr p.right]

def extract (b : ℕ) : List Act := p.load ++ if p.right+p.bits=b then [] else [.band p.mask]

def field (b t : ℕ) : List Act := p.extract b ++ if t=0 then [] else [.shl t]

lemma load_value (h : p.Valid b slot m) (r : Stable slot m s) :
    state b s p.load = s.put (m p.source >>> p.right) ∧ weight b s p.load = 1 := by
  by_cases e : p.right = 0
  · simp [load,e,state,weight,State.update,State.weight,r p.source h.distinct]
  · simp [load,e,state,weight,State.update,State.weight,State.put,r p.source h.distinct]

lemma extract_value (h : p.Valid b slot m) (r : Stable slot m s) :
    state b s (p.extract b) = s.put (p.read m) ∧ weight b s (p.extract b) = 1 := by
  obtain ⟨e,y⟩ := p.load_value h r
  rw [extract,state_append,weight_append,e,y]
  by_cases k : p.right+p.bits = b
  · rw [if_pos k,p.top h k];exact ⟨rfl,rfl⟩
  obtain ⟨n,c⟩ := h.trim k
  simp [k,state,weight,State.update,State.weight,State.put,r p.mask n,c,
    Nat.and_two_pow_sub_one_eq_mod,read]

lemma value (h : p.Valid b slot m) (r : Stable slot m s) (ht : p.bits+t ≤ b) :
    state b s (p.field b t) = s.put (p.read m <<< t) ∧ weight b s (p.field b t) = 1 := by
  obtain ⟨e,y⟩ := p.extract_value h r
  rw [field,state_append,weight_append,e,y]
  by_cases k : t=0
  · simp [k,state,weight]
  simp [k,state,weight,State.update,State.weight,State.put,
    Nat.mod_eq_of_lt (room (p.bound m) ht)]

def chunk (b slot t : ℕ) (used : Bool) : List Act :=
  (if used then [.store slot] else []) ++ p.field b t ++ if used then [.bor slot] else []

lemma chunk_value (h : p.Valid b slot m) (r : Stable slot m s) (ht : p.bits+t ≤ b)
    (used : Bool) :
    Stable slot m (state b s (p.chunk b slot t used)) ∧
    (state b s (p.chunk b slot t used)).acc = (if used then s.acc else 0) ||| (p.read m <<< t) ∧
    weight b s (p.chunk b slot t used) = 1 := by
  cases used with
  | false =>
    obtain ⟨u,w⟩ := p.value h r ht
    simp only [chunk,Bool.false_eq_true,if_false,List.nil_append,List.append_nil,u,w,
      Nat.zero_or,State.put]
    exact ⟨r,trivial,trivial⟩
  | true =>
    obtain ⟨u,w⟩ := p.value h (r.write (b:=b)) ht
    simp only [chunk,if_true,state,weight,state_append,
      weight_append,u,w]
    refine ⟨r.write (b:=b),?_,rfl⟩
    change ((_ ||| Function.update s.mem slot s.acc slot) : ℕ) = _
    rw [Function.update_self,Nat.or_comm]
    rfl

end Span
end AtgCheck.IslandRam
