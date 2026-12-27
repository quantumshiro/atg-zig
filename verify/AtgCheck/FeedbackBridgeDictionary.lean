import AtgCheck.FeedbackBridgeProduct

/-! A common code image containing every signed ternary table on three
binary arguments. The schedule lists table indices and local pin addresses,
independent of the data and the read-only source. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset StageDescent.Series
open scoped Classical Topology

namespace Dictionary
abbrev Symbol := Option Bool
abbrev Table := Word 3 → Symbol
abbrev Slot := (Table × Word 3) × Bool

def size : ℕ := 3^8 * 8 * 2

theorem cardinal : Fintype.card Slot = size := by
  unfold Slot
  rw [Fintype.card_prod,Fintype.card_prod]
  have h : Fintype.card Table = 3^8 := by
    unfold Table Symbol
    rw [Fintype.card_fun,Fintype.card_option,Fintype.card_bool,words]
    norm_num
  rw [h,words,Fintype.card_bool]
  rfl

theorem eventual : ∀ᶠ n in atTop, size ≤ (h n)^2 := by
  filter_upwards [eventually_ge_atTop 9] with n hn
  exact (by decide : size ≤ (h 9)^2).trans
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hn) 2)

def trit : Symbol → Fin 3
  | none => 0
  | some false => 1
  | some true => 2

theorem trit_inj : Function.Injective trit := by
  rintro (_|(_|_)) (_|(_|_)) p <;> first | rfl | contradiction

def rank : {n : ℕ} → (Fin n → Fin 3) → Fin (3^n)
  | 0, _ => ⟨0,by decide⟩
  | n+1, f =>
    let tail := rank (n:=n) (fun i => f i.succ)
    ⟨(f 0).val + 3*tail.val,by rw [pow_succ]; omega⟩

theorem rank_inj {n : ℕ} : Function.Injective (@rank n) := by
  induction n with
  | zero => intro f g _; funext i; exact Fin.elim0 i
  | succ n ih =>
    intro f g he
    have same := congrArg Fin.val he
    simp only [rank] at same
    have tail : (fun i : Fin n => f i.succ) = (fun i : Fin n => g i.succ) :=
      ih (Fin.ext (by omega))
    funext i
    refine Fin.cases ?_ (fun j => congrFun tail j) i
    exact Fin.ext (by omega)

def row (w : Word 3) : Fin 8 :=
  ⟨4*(w 0).toNat + 2*(w 1).toNat + (w 2).toNat,by
    cases w 0 <;> cases w 1 <;> cases w 2 <;> decide⟩

theorem row_inj : Function.Injective row := by
  intro v w h
  have p := congrArg Fin.val h
  simp only [row] at p
  have one (x : Bool) : x.toNat ≤ 1 := by cases x <;> decide
  have inj : Function.Injective Bool.toNat := by rintro (_|_) (_|_) <;> decide
  have := one (v 1)
  have := one (v 2)
  have := one (w 1)
  have := one (w 2)
  funext i
  fin_cases i <;> apply inj <;> simp only [Fin.isValue,Fin.reduceFinMk] <;> omega

def number (t : Table) := rank (Function.extend row (trit ∘ t) (fun _ => 0))

theorem number_inj : Function.Injective number := by
  intro f g eq
  funext i
  have e := congrFun (rank_inj eq) (row i)
  rw [row_inj.extend_apply,row_inj.extend_apply] at e
  exact trit_inj e

variable {d : ℕ} (h : size ≤ d)

def address : Slot ↪ Fin d where
  toFun z := ⟨2*(8*(number z.1.1).val + (row z.1.2).val) + z.2.toNat, by
    have lim : (number z.1.1).val < 6561 := (number z.1.1).isLt
    have bound : 104976 ≤ d := h
    have one : z.2.toNat ≤ 1 := by cases z.2 <;> decide
    omega⟩
  inj' := by
    rintro ⟨⟨t,v⟩,b⟩ ⟨⟨u,w⟩,c⟩ he
    have e := congrArg Fin.val he
    dsimp only at e
    have one (x : Bool) : x.toNat ≤ 1 := by cases x <;> decide
    have := one b
    have := one c
    have ht : t = u := number_inj (Fin.ext (by omega))
    have hv : v = w := row_inj (Fin.ext (by omega))
    have hb : b = c := by cases b <;> cases c <;> simp_all
    rw [ht,hv,hb]

def payload (z : Slot) : Bool :=
  let x := z.1.1 z.1.2
  if z.2 then x.getD false else x.isSome

def program := Function.extend (address h) payload (fun _ => false)
def lookup (q : Word d) (t : Table) (w : Word 3) :=
  sign (q (address h ((t,w),false))) (q (address h ((t,w),true)))

def symbol (n : ℤ) : Symbol := if n = 0 then none else some (decide (n < 0))

theorem fetch (f : Word 3 → ℤ) (small : ∀ w, |f w| ≤ 1) (w : Word 3) :
    lookup h (program h) (symbol ∘ f) w = f w := by
  unfold lookup program
  rw [(address h).injective.extend_apply,(address h).injective.extend_apply]
  have := abs_le.mp (small w)
  have cases : f w = -1 ∨ f w = 0 ∨ f w = 1 := by omega
  rcases cases with e|e|e <;> simp [payload,sign,symbol,e]

variable {k : ℕ}
def load (q : Word d) (f : Product.Factor k 3) : Product.Factor k 3 where
  pins := f.pins
  rule := lookup h q (symbol ∘ f.rule)
  bounded w := by unfold lookup sign;split_ifs <;> norm_num

theorem loaded (f : Product.Factor k 3) : load h (program h) f = f := by
  have eq : lookup h (program h) (symbol ∘ f.rule) = f.rule := funext (fetch h _ f.bounded)
  unfold load
  simp only [eq]

end Dictionary
variable {F : Type} {frame : Bundle F} {s : Size} {d t v D : ℕ}
  {u : Board frame s d t} {y : Display u.Input frame.Index v D}
  {p : Catalog y.Port frame.Index}

open Placement

structure Processor (p : Catalog y.Port frame.Index) where
  schedule : Key p → Fin t → List (Product.Factor u.pins 3)
  limit : ℕ
  count : ∀ k i, (schedule k i).length ≤ limit
  bits : Dictionary.size ≤ d
  code : 4*(Product.cost 3 * limit + 1)+8 ≤ u.commands
  time : 4*(Product.cost 3 * limit + 1)+7 ≤ u.steps
  rom : u.commands < 2^u.width
  regs : u.addr 7 < 2^u.width

namespace Processor
variable (a : Processor p)

def gates (q : Word d) (k : Key p) (i : Fin t) :=
  Product.circuit ((a.schedule k i).map (Dictionary.load a.bits q))

theorem space (q : Word d) (k : Key p) (i : Fin t) : u.Space (a.gates q k i) := by
  have len : (a.gates q k i).gates.length ≤ Product.cost 3 * a.limit + 1 :=
    (Product.length _).trans (by rw [List.length_map]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (a.count _ _)) _)
  exact ⟨(Nat.add_le_add_right (Nat.mul_le_mul_left _ len) _).trans a.code,
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ len) _).trans a.time,
    a.rom,(Nat.add_le_add_left (Product.top _) _).trans_lt a.regs⟩

def image (q : Word d) : Image p :=
  ⟨a.gates q,fun k i => (a.space q k i).capacity⟩

def boot (script : Script p) : Boot p :=
  ⟨script,fun q => (a.image q).firmware⟩

variable {script : Script p} (w : Placement (a.boot script))
def localRules := ∀ k i x, Product.scores x (a.schedule k i) = w.charge k i x

theorem good (ok : a.localRules w) : w.Good (a.image (Dictionary.program a.bits)) := by
  intro k i x
  have eq : Dictionary.load (k:=u.pins) a.bits (Dictionary.program a.bits) = id :=
    funext (Dictionary.loaded a.bits)
  change (a.gates _ k i).answer x = _
  rw [gates,eq,List.map_id,Product.exact,ok]

theorem universal (ok : a.localRules w) :
    ∀ q, Loaded ((a.boot script).system.run (a.boot script).system.advice
      (Dictionary.program a.bits) q) ((a.boot script).system.plan q) q u.devices :=
  w.executes (a.good w ok) rfl

theorem self (ok : a.localRules w) :
    ((a.boot script).system.controller (Dictionary.program a.bits)).Z (network u.devices) =
      frame.Y ℝ + ((a.boot script).system.plan (Dictionary.program a.bits)).reduced :=
  (a.universal w ok _).exact

end Processor
end AtgCheck.Feedback.Bridge
