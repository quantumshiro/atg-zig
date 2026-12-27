import AtgCheck.TaskPanel
import AtgCheck.TagMemory

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! Big-endian words and the exact query address.
An input field may be split at any unaligned boundary. -/
namespace Word

def binary : List Bool → ℕ
  | [] => 0
  | x::xs => x.toNat * 2^xs.length + binary xs

theorem bound (xs : List Bool) : binary xs < 2^xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [binary,List.length_cons,pow_succ]
    cases x <;> simp only [Bool.toNat_false,Bool.toNat_true,zero_mul,one_mul] <;> omega

theorem append (xs ys : List Bool) :
    binary (xs++ys) = binary xs * 2^ys.length + binary ys := by
  induction xs with
  | nil => simp [binary]
  | cons x xs ih =>
    rw [List.cons_append,binary,List.length_append,ih,binary,pow_add]
    ring

theorem join (xs ys : List Bool) (k : ℕ) :
    (binary ys <<< k ||| binary xs <<< (ys.length+k)) = binary (xs++ys) <<< k := by
  have h := Nat.shiftLeft_add_eq_or_of_lt (bound ys) (binary xs)
  rw [Nat.or_comm,Nat.shiftLeft_add,←Nat.shiftLeft_or_distrib,←h,append,
    Nat.shiftLeft_eq (binary xs)]

theorem inject {xs ys : List Bool} (len : xs.length = ys.length)
    (h : binary xs = binary ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      have l := Nat.succ.inj len
      rw [binary,binary,l] at h
      have a := (bound xs).trans_eq (congrArg (2^·) l)
      have b := bound ys
      have e : x=y := by
        cases x <;> cases y <;> simp_all only [Bool.toNat_false,Bool.toNat_true,
          zero_mul,one_mul] <;> omega
      subst y
      exact congrArg (x :: ·) (ih l (Nat.add_left_cancel h))

def code {n : ℕ} (f : Fin n → Bool) : Fin (2^n) :=
  ⟨binary (List.ofFn f),by simpa using bound (List.ofFn f)⟩

theorem code_injective (n : ℕ) : Function.Injective (code (n:=n)) := by
  intro f g h
  exact List.ofFn_injective (inject (by simp) (congrArg Fin.val h))

def rank (n : ℕ) : (Fin n → Bool) ≃ Fin (2^n) :=
  Equiv.ofBijective code (Fintype.bijective_iff_injective_and_card _ |>.mpr
    ⟨code_injective _,by simp⟩)

theorem quotient (xs ys : List Bool) :
    binary (xs++ys) / 2^ys.length = binary xs := by
  rw [append, Nat.add_comm,Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (bound ys), zero_add]

theorem suffix (xs ys : List Bool) :
    binary (xs++ys) % 2^ys.length = binary ys := by
  rw [append,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (bound ys)]

theorem extract (x y z : List Bool) :
    (binary (x++y++z) >>> z.length &&& (2^y.length-1)) = binary y := by
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,quotient,suffix]

theorem extractLeft (y z : List Bool) :
    binary (y++z) >>> z.length = binary y := by
  rw [Nat.shiftRight_eq_div_pow,quotient]

theorem zeroes (n : ℕ) : binary (List.replicate n false) = 0 := by
  induction n <;> simp_all [List.replicate_succ,binary]

theorem padded (xs : List Bool) (n : ℕ) :
    binary (xs++List.replicate n false) = binary xs <<< n := by
  rw [append,List.length_replicate,zeroes,add_zero,Nat.shiftLeft_eq]

lemma read {n : ℕ} (f : Fin n → Bool) (i : Fin n) :
    (code f).val.testBit (n-1-i.val) = f i := by
  change (binary (List.ofFn f)).testBit _ = _
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let g (j : Fin n) := f j.succ
    have h : binary (List.ofFn g) < 2^n := by simpa using bound (List.ofFn g)
    rw [List.ofFn_succ,binary,List.length_ofFn,mul_comm,Nat.testBit_two_pow_mul_add _ h]
    cases i using Fin.cases with
    | zero =>
      simp only [Nat.succ_sub_one,Fin.val_zero,Nat.sub_zero,lt_self_iff_false,if_false,Nat.sub_self]
      cases f 0 <;> decide
    | succ j =>
      rw [Nat.succ_sub_one,Fin.val_succ,if_pos (show n-(j.val+1)<n by omega),
        show n-(j.val+1) = n-1-j.val by omega]
      exact ih g j

theorem masked {n : ℕ} (f g : Fin n → Bool) :
    (code f).val &&& (code g).val = (code (fun i => f i && g i)).val := by
  let z : Fin (2^n) := ⟨_,Nat.and_lt_two_pow (code f).val (code g).isLt⟩
  obtain ⟨w,hw⟩ := (rank n).surjective z
  have eq : (code w).val = (code f).val &&& (code g).val := congrArg Fin.val hw
  have same : w = fun i => f i && g i := by
    funext i
    rw [←read w i,eq,Nat.testBit_and,read,read]
  exact eq.symm.trans (by rw [same])

lemma code_zero (n : ℕ) : (code (n:=n) (fun _ => false)).val = 0 := by
  change binary _ = _
  rw [List.ofFn_const]
  apply zeroes

theorem valid {n : ℕ} (f pad : Fin n → Bool) :
    (code f).val &&& (code pad).val = 0 ↔ ∀ i, pad i = true → f i = false := by
  rw [masked,← code_zero n,←Fin.ext_iff,(code_injective n).eq_iff,funext_iff]
  exact forall_congr' fun i => by cases f i <;> cases pad i <;> decide

end Word
end AtgCheck.IslandRam
