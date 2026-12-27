import AtgCheck.FeedbackBridgeFlash

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology


namespace Bridge
open StageDescent.Series

/-! A signed Boolean straight-line circuit. A gate may reuse any
earlier bit and may replace an earlier register. Input reads
address individual bits of the contiguous packed input. -/
open AtgCheck.IslandRam

abbrev Bits := ℕ → Bool
inductive Gate (k : ℕ)
  | fixed (v : Bool)
  | pin (i : Fin k)
  | neg (i : ℕ)
  | meet (i j : ℕ)
  | join (i j : ℕ)

abbrev Step (k : ℕ) := ℕ × Gate k

namespace Gate
variable {k : ℕ}

def eval (x : Word k) (r : Bits) : Gate k → Bool
  | .fixed v => v
  | .pin i => x i
  | .neg i => !(r i)
  | .meet i j => r i && r j
  | .join i j => r i || r j

def next (x : Word k) (r : Bits) (g : Step k) := Function.update r g.1 (eval x r g.2)
def after (x : Word k) (r : Bits) (gs : List (Step k)) := gs.foldl (next x) r

end Gate

structure Circuit (k : ℕ) where
  gates : List (Step k)
  accept : ℕ
  negative : ℕ

def sign (p n : Bool) : ℤ := if p then (if n then -1 else 1) else 0

namespace Circuit
variable {k : ℕ} (c : Circuit k)
def result (x : Word k) := Gate.after x (fun _ => false) c.gates
def answer (x : Word k) := sign (c.result x c.accept) (c.result x c.negative)
theorem unit (x : Word k) : |c.answer x| ≤ 1 := by
  simp [answer,sign,apply_ite abs]
  split <;> norm_num

end Circuit

namespace Board
variable {F : Type} {frame : Bundle F} {z : Size} {d t : ℕ} (u : Board frame z d t)

def addr (i : ℕ) := u.words+1+i
def place := Contiguous.plan u.pos u.pins

def instruction : Gate u.pins → List Act
  | .fixed v => [.lit v.toNat]
  | .pin i =>
      let p := (u.place.place i).1
      [.load p.1.val,.shr (u.width-1-p.2.val),.band u.words]
  | .neg i => [.lit 1,.sub (u.addr i)]
  | .meet i j => [.load (u.addr i),.band (u.addr j)]
  | .join i j => [.load (u.addr i),.bor (u.addr j)]

structure Has (x : Word u.pins) (r : Bits) (s : State) : Prop where
  input : ∀ i : Fin u.words, s.mem i.val = u.packed x i
  one : s.mem u.words = 1
  regs : ∀ i, s.mem (u.addr i) = (r i).toNat

namespace Has
variable {u} {x : Word u.pins} {r : Bits} {s : State} (h : u.Has x r s)

theorem mask (m k : ℕ) : (m >>> k &&& 1) = (m.testBit k).toNat := by
  rw [show (1:ℕ) = 2^1 - 1 by decide,Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq]
  change (m / 2^k) % 2 = (decide (_ % 2 = 1)).toNat
  rcases Nat.mod_two_eq_zero_or_one (m / 2^k) with hp | hp <;> simp [hp]

include h

lemma pin (i : Fin u.pins) :
    (s.mem (u.place.place i).1.1.val >>> (u.width-1-(u.place.place i).1.2.val) &&&
      s.mem u.words) = (x i).toNat := by
  erw [h.input (u.place.place i).1.1,h.one,mask,packed,IslandRam.Word.read]
  exact congrArg Bool.toNat (u.place.component x i)

lemma gate (g : Gate u.pins) :
    state u.width s (u.instruction g) = s.put (Gate.eval x r g).toNat ∧
      weight u.width s (u.instruction g) = 1 := by
  have neg (i : ℕ) : (1 + 2^u.width - (r i).toNat) % 2^u.width = (!r i).toNat := by
    have gt : 1 < 2^u.width := Nat.one_lt_two_pow u.pos.ne'
    cases r i
    · simp [Nat.add_mod_right,Nat.mod_eq_of_lt gt]
    simp
  cases g with
  | fixed v => exact ⟨rfl,rfl⟩
  | pin i =>
    refine ⟨?_,rfl⟩
    exact congrArg s.put (h.pin i)
  | neg i =>
    refine ⟨?_,rfl⟩
    simp [instruction,state,State.update,State.put,h.regs,neg,Gate.eval]
  | meet i j =>
    refine ⟨?_,rfl⟩
    simp [instruction,state,State.update,State.put,h.regs,Gate.eval]
    cases r i <;> cases r j <;> rfl
  | join i j =>
    refine ⟨?_,rfl⟩
    simp [instruction,state,State.update,State.put,h.regs,Gate.eval]
    cases r i <;> cases r j <;> rfl

end Has
end Board

end Bridge
end AtgCheck.Feedback
