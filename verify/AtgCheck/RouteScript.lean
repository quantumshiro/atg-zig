import AtgCheck.RouteSeries
import AtgCheck.RouteCertificate

/-! Two finite arrays of read tables and correction factors, with
one copied auxiliary coordinate per letter and arbitrary rectangular
endpoint maps. The original matrix product has no reset factors. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open Radix Event AtgCheck.Circuit
variable {K A V : Type}
namespace Bank
variable {B : Bank J K} {r t : ℕ} {P : Drawing}

abbrev Letters (r t : ℕ) := Fin r ⊕ Fin t

def serial : Letters r t → ℕ
  | .inl i => i.val
  | .inr i => r+2+i.val

def decode (r t k : ℕ) : Option (Letters r t) :=
  if h : k < r then some (.inl ⟨k,h⟩)
  else if h : r+2 ≤ k ∧ k-(r+2) < t then some (.inr ⟨k-(r+2),h.2⟩)
  else none

@[simp] lemma decode_serial (i : Letters r t) : decode r t (serial i) = some i := by
  rcases i with i|i
  · simp [serial,decode]
  simp [serial,decode,show ¬r+2+i.val < r by omega]

@[simp] lemma decode_first : decode r t r = none := by simp [decode]
@[simp] lemma decode_second : decode r t (r+1) = none := by simp [decode]

def whenB (single : Bool) (n : ℕ) := if single then Operation.alone n else Operation.B n

def action (single : Bool) : Letters r t → Operation
  | .inl i => .A (r - (i.val+1))
  | .inr i => whenB single i.val

def eventCode (single : Bool) (r t k : ℕ) : Operation :=
  match decode r t k with
  | some i => action single i
  | none => if k = r then .resetF else .resetE

lemma original_action (single : Bool) (i : Letters r t) : Original (action single i) := by
  rcases i with i|i
  · trivial
  cases single <;> trivial

lemma step_count (single : Bool) (i : Letters r t) :
    (action single i).count ≤ r + t + 2 := by
  rcases i with i|i <;> cases single <;> simp [action,whenB,Operation.count] <;> omega

structure Script (B : Bank J K) (A V : Type) (T : Labels (Letters r t)) where
  input : B.Store A → T.Endpoint → V
  out : T.Endpoint → B.Store A → V
  table : Letters r t → B.Table A V
  rank : Letters r t → ℕ
  left : ∀ i, B.Store A → Fin (rank i) → V
  right : ∀ i, Fin (rank i) → B.Store A → V
  project : ∀ i, A → T.alphabet i

namespace Script
variable {T : Labels (Letters r t)} (D : Script B A V T)

def execution (single : Bool) : Execution B A V T.Entry where
  initial := if single then .alone 0 else .A r
  op e := eventCode single r t e.serial
  table e := (decode r t e.serial).map D.table

variable [Fintype J]

def gate (single : Bool) (i : Letters r t) : Gate (B.Store A) V T.Entry where
  read := B.address (action single i) (D.table i)
  rank := D.rank i
  left := D.left i
  right := D.right i
  seen x u := decide (T.recorded x i = D.project i u.2.2.2)

def product (single : Bool) : B.Product A V T.Entry where
  start u x := D.input u (T.endpoint false x)
  finish x u := D.out (T.endpoint true x) u
  stages := (List.ofFn fun i => D.gate single (.inr i)).reverse ++
    (List.ofFn fun i => D.gate single (.inl i)).reverse

lemma stages (single : Bool) : (D.product single).stages.length = r+t := by
  simp [product,Nat.add_comm]

def read (P : Drawing) (s : ℝ) (i : Letters r t) : B.Tick A V T.Entry :=
  B.packet P s (serial i) (some (D.gate P.single i)) (sample s (T.pos i)) (T.pos i)
    (line P.η (sample s (T.pos i)))

def readA (P : Drawing) (s : ℝ) (i : Fin r) := D.read P s (.inl i)
def readB (P : Drawing) (s : ℝ) (i : Fin t) := D.read P s (.inr i)

lemma read_op (P : Drawing) (i : Letters r t) :
    (D.execution P.single).op (D.read P s i) = action P.single i := by
  simp [execution,read,packet,eventCode]

lemma read_table (P : Drawing) (i : Letters r t) :
    (D.execution P.single).table (D.read P s i) = some (D.table i) := by
  simp [execution,read,packet]

lemma read_off (i : Letters r t) : Event.off (D.read P s i) = T.pos i := packet_off

end Script
end Bank
end AtgCheck.Route
