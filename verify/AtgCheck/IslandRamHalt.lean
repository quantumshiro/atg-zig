import AtgCheck.IslandRamExact

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! Bounded canonical tapes. Every nonzero run has one source
choice and unused instruction slots are forced to zero. -/

structure Slots (b n : ℕ) where
  tape : Tape
  size : tape.length = n
  fits : ∀ x ∈ tape, x < 2^b

namespace Slots
variable {b n : ℕ}

theorem ext {x y : Slots b n} (h : x.tape = y.tape) : x=y := by
  cases x;cases y;congr

def read (x : Slots b n) (i : Fin n) : Fin (2^b) :=
  ⟨x.tape[i.val]'(x.size.symm ▸ i.isLt),x.fits _ (List.getElem_mem _)⟩

theorem read_inj : Function.Injective (read (b:=b) (n:=n)) := by
  intro x y h
  apply ext
  refine List.ext_getElem (x.size.trans y.size.symm) (fun i hi _ => ?_)
  exact congrArg Fin.val (congrFun h ⟨i,hi.trans_eq x.size⟩)

instance : Fintype (Slots b n) := Fintype.ofInjective read read_inj

def pad (xs : Tape) (size : xs.length < n) (fits : ∀ x ∈ xs, x < 2^b) : Slots b n where
  tape := xs ++ zeros (n-xs.length)
  size := by rw [List.length_append,zeros_length]; omega
  fits x h := (List.mem_append.mp h).elim (fits x) (Exact.zeros_fit _ _ x)
end Slots

namespace Exact

variable {b n : ℕ} {P : Type} {c : Code} {f : P → Tape} {a : P → ℤ}
  {pre : Inv} {post : P → Inv} (z : Exact b c f a pre post)
  (size : ∀ p, (f p).length < n)

def halt (c : Code) := c ++ [.accept,.reject]

def assignment (p : P) : Slots b n := Slots.pad (f p) (size p) (z.fits p)

include z size

theorem one : Function.Injective (z.assignment size) :=
  fun _ _ h => (z.unique (congrArg Slots.tape h)).1

theorem execute {s : State} (hs : pre s) (p : P) :
    run b s (halt c) (z.assignment size p).tape = a p := by
  obtain ⟨y,_,e⟩ := z.enter hs p
  rw [assignment,Slots.pad,halt,e]
  have h : 0 < n-(f p).length := Nat.sub_pos_of_lt (size p)
  obtain ⟨m,u⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [u,zeros_cons,accept,zeros_length,if_pos rfl,mul_one]

theorem recover {s : State} (hs : pre s) {v : Slots b n} (h : run b s (halt c) v.tape ≠ 0) :
    ∃! p, z.assignment size p = v := by
  obtain ⟨p,tail,t⟩ := z.complete hs h
  obtain ⟨y,_,e⟩ := z.enter hs p
  rw [halt,t,e] at h
  have eq : tail = zeros tail.length := by
    cases tail with
    | nil => rfl
    | cons k u =>
      rw [run] at h
      rw [List.length_cons]
      by_contra bad
      rw [if_neg bad,mul_zero] at h
      contradiction
  have hv : z.assignment size p = v := by
    apply Slots.ext
    have hv := v.size
    rw [t,List.length_append] at hv
    change f p ++ zeros (n-(f p).length) = v.tape
    rw [t,show n - (f p).length = tail.length by omega,←eq]
  exact ⟨p,hv,fun i hi => z.one size (hi.trans hv.symm)⟩

theorem total [Fintype P] {s : State} (hs : pre s)
    (m : ℤ → ℤ) (zero : m 0 = 0) :
    ∑ g : Slots b n, m (run b s (halt c) g.tape) = ∑ p, m (a p) := by
  symm
  refine Fintype.sum_of_injective (z.assignment size) (z.one size) _ _ ?_
    (fun p => congrArg m (z.execute size hs p).symm)
  intro g h
  by_cases r : run b s (halt c) g.tape = 0
  · rw [r,zero]
  exact (h (z.recover size hs r).exists).elim

end Exact
end AtgCheck.IslandRam
