import AtgCheck.IslandRamEvidence

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! From a relative program and initial state to the finite tagged
verifier, with a separately allocated final rejection opcode. -/

theorem appended (b : ℕ) (s : State) (c : Code) (t : Tape) :
    run b s (c++[.reject]) t = run b s c t := by
  induction t generalizing s c with
  | nil => rfl
  | cons g t ih =>
    cases c with
    | nil => rfl
    | cons i c =>
      rw [List.cons_append]
      cases i with
      | accept | reject => rfl
      | act a | guess => simp only [run,ih]
      | branch k =>
        rw [run,run,jump,jump]
        by_cases h : s.acc=0
        · rw [if_pos h,if_pos h]
          rcases le_or_gt k c.length with h|h
          · rw [List.drop_append_of_le_length h,ih]
          have a : (c++[Op.reject]).length ≤ k := by simp;omega
          rw [List.drop_eq_nil_of_le a,List.drop_eq_nil_of_le h.le]
        rw [if_neg h,if_neg h,ih]

namespace Region
variable {I : Type} [Fintype I] {g : I → Graph} {k b : ℕ}
  (hb : 0 < b) (p : Ports g k) (x : Fin k → Bool)

theorem zero (i : ℕ) (h : size g k b ≤ i) : memory hb p x i = 0 := by
  have t : ¬ ∃ a, (locate g k b a).val = i :=
    fun w => (not_lt.mpr h) (w.choose_spec ▸ (locate g k b w.choose).isLt)
  simp [memory,Function.extend,t]
end Region

structure Link (b n : ℕ) where
  code : Code
  size : ℕ
  data : Mem
  zero : ∀ i, size ≤ i → data i = 0

namespace Link
variable {b n : ℕ} (u : Link b n)

def bus (r : Slots b n) : Bus :=
  ⟨b,Assembly.compile u.code,u.size,u.data,r.tape⟩

def cycles := 2*(u.code.length+1) + u.size + 4*n

def value (r : Slots b n) := run b ⟨0,u.data⟩ (u.code++[.reject]) r.tape

theorem time (r : Slots b n) : (u.bus r).cycles = u.cycles := by
  simp [Bus.cycles,Bus.image,Bus.beginData,Bus.base,bus,Assembly.length,r.size,cycles]

theorem result (r : Slots b n) {z : ℕ} (h : u.cycles ≤ 2^z) :
    Bus.sign ((u.bus r).device.run (2^z)).1 = u.value r := by
  have hr : (u.bus r).Initialized := u.zero
  have q := Bus.value hr ((u.time r).trans_le h)
  rw [Device.final] at q
  exact q.trans ((Assembly.correct _ _ _ _).trans (appended _ _ _ _).symm)

end Link
end AtgCheck.IslandRam
