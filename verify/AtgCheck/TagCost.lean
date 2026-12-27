import AtgCheck.TagMemory

/-! Binary gate and tag counts for the §11 word verifier.
A use of an argument first inserts a ternary copy, hence a binary
operation costs three gates and a bit selection costs nine. -/
namespace AtgCheck.Tag.Cost
open Column

def decoder (b : ℕ) := 2*(b-5) + 16*(6*4+3) + 8*3 + 8
def add (b : ℕ) := 15*b-9
def guess (b : ℕ) := 3*b+14
def access (b : ℕ) := guess b + 9*b + 6*b + 3
def barrel (b k : ℕ) := 9*b*k + 3*(b-k) + 3 + 3*b

/-- The last parameter is the number of controlled shifts. -/
def step (b k : ℕ) :=
  7*add b + 4*access b + decoder b + guess b + 2*barrel b k + 180*b+46

theorem word (b k : ℕ) (hb : 5 ≤ b) :
    decoder b ≤ 100*b ∧ step b k ≤ 500*b*(1+k) := by
  simp only [step,access,barrel,decoder,add,guess,mul_add,mul_one,mul_assoc]
  omega

structure Processor where
  b : ℕ
  code : ℕ
  input : ℕ
  steps : ℕ

namespace Processor
variable (p : Processor)
def count := 2*p.code + p.input + 4*p.steps
def instructions := p.code + p.input + p.steps
def levels := Nat.clog 2 p.b
def key := 2+2*p.b
def raw := 3+4*p.b
def pins := (2*p.code+p.input)*p.b
def clock := 4 + p.code*decoder p.b + p.steps*step p.b p.levels
def adjacent := p.count * (12*p.b+9)
def budget := p.clock+p.adjacent+p.pins

theorem records : p.count ≤ 4*p.instructions := by
  unfold count instructions
  omega

theorem local_bound (hb : 5 ≤ p.b) :
    p.budget ≤ 4 + 700*p.instructions*p.b*(1+p.levels) := by
  have ⟨d,h⟩ := word p.b p.levels hb
  have D := Nat.mul_le_mul_left p.code d
  have H := Nat.mul_le_mul_left p.steps h
  have F := Nat.mul_le_mul p.records (show 12*p.b+9 ≤ 14*p.b by omega)
  simp only [budget, clock, adjacent, pins, instructions] at *
  nlinarith only [D,H,F, Nat.zero_le (p.code*p.b), Nat.zero_le (p.input*p.b),
    Nat.zero_le (p.steps*p.b), Nat.zero_le (p.input*p.b*p.levels),
    Nat.zero_le (p.steps*p.b*p.levels), Nat.zero_le (p.code*p.b*p.levels)]

end Processor

structure Sorter where
  g : ℕ
  w : ℕ
  r : ℕ
  calls : ℕ
  fields : ℕ

namespace Sorter
variable (s : Sorter) (p : Processor)
def length := 2^s.g
def stride := p.raw+1+s.r
def compare := 1+p.key+s.r
def pad := s.fields*s.w - s.stride p
def column := s.length*(s.fields*(s.w+s.g)+2*s.pad p) +
  (s.length-1)*(12*s.compare p+2)
def gates := 2+2*2^s.r+s.calls*s.column p
def ports := s.calls*s.length*s.fields*(2*s.w+s.g)
def total := s.gates p + s.ports + p.budget

theorem column_bound (w : s.g ≤ s.w) (fits : s.stride p ≤ s.fields*s.g) :
    s.column p ≤ s.length * (18*(s.fields*s.w)) := by
  have enough : s.stride p ≤ s.fields*s.w := fits.trans (Nat.mul_le_mul_left _ w)
  have k : s.compare p + 1 ≤ s.stride p := by
    unfold compare stride Processor.raw Processor.key
    omega
  have width : s.fields*(s.w+s.g)+2*s.pad p ≤ 4*(s.fields*s.w) := by
    rw [pad,mul_add]
    have a := Nat.mul_le_mul_left s.fields w
    omega
  have key : 12*s.compare p+2 ≤ 14*(s.fields*s.w) := by omega
  refine (Nat.add_le_add (Nat.mul_le_mul_left s.length width)
    (Nat.mul_le_mul (Nat.sub_le s.length 1) key)).trans ?_
  exact le_of_eq (by ring)

theorem sort_bound (w : s.g ≤ s.w) (fits : s.stride p ≤ s.fields*s.g) :
    s.gates p+s.ports ≤ 2+2*2^s.r + 21*(s.calls*s.length)*(s.fields*s.w) := by
  have h := Nat.mul_le_mul_left s.calls (s.column_bound p w fits)
  have v := Nat.mul_le_mul_left (s.calls*s.length*s.fields) (show 2*s.w+s.g ≤ 3*s.w by omega)
  unfold gates ports
  linarith only [h,v]

end Sorter
end AtgCheck.Tag.Cost
