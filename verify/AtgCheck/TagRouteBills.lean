import AtgCheck.TagRouteControl

/-! Physical flow of variable demands and catalyst reserves. The last two fields count corrected bits, separately from the words needed to transmit them. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Traffic
open Motif
variable {Z : Type} {w m H L j : ℕ} {P : Params} {U : Rules} {D : Settings}
  {q : I → Atom} {p y r : Ledger I} {u v : I → ℕ}

structure Bill (I Z : Type) where
  draw : Z → ℕ
  give : Z → ℕ
  take : I → ℕ
  back : I → ℕ
  closed : I → ℕ
  wires : Kind → ℕ
  pads : ℕ
  low : ℕ
  high : ℕ

namespace Bill

def empty : Bill I Z := ⟨0,0,0,0,0,0,0,0,0⟩
def join (A B : Bill I Z) : Bill I Z :=
  ⟨A.draw+B.draw,A.give+B.give,A.take+B.take,A.back+B.back,A.closed+B.closed,
    A.wires+B.wires,A.pads+B.pads,A.low+B.low,A.high+B.high⟩

def more (A : Bill I Z) := A.low + A.high

variable [Fintype I] [Fintype Z]

def axes (a : Z → ℕ) := ∑ i, a i
def length (P : Params) (u : Kind → ℕ) := need (Kind.cost P.M) u
def debit (P : Params) (u : Z → ℕ) := 2*P.M*axes u
def padding (P : Params) (w j : ℕ) := P.fee*j*w

def value (P : Params) (q : I → Atom) (w : ℕ) (A : Bill I Z) :=
  need (Family.top q) A.closed + length P A.wires + debit P A.give -
    debit P A.draw + padding P w A.pads

omit [Fintype Z] in
@[simp] lemma need_join (x : I → ℝ) (u v : I → ℕ) : need x (u+v) = need x u + need x v := by
  simp [need,add_mul,sum_add_distrib]

omit [Fintype Z] in
@[simp] lemma need_zero (x : I → ℝ) : need x 0 = 0 := by simp [need]

lemma join_value (P : Params) (q : I → Atom) (w : ℕ) (A B : Bill I Z) :
    (A.join B).value P q w = A.value P q w+B.value P q w := by
  simp only [join,value,length,debit,padding,axes,Pi.add_apply,sum_add_distrib,need_join,
    Nat.cast_add]
  ring

lemma zero (P : Params) (q : I → Atom) (w : ℕ) :
    (empty : Bill I Z).value P q w = 0 := by
  simp [value,empty,length,padding,debit,axes]

end Bill

def price (U : Rules) := U.C * Picture.margin U.q U.s
def bank (U : Rules) (w : ℕ) := U.r * ⌈U.α⌉₊ * w

structure Post (Z : Type) [Fintype I] [Fintype Z] (P : Params) (q : I → Atom)
    (n w : ℕ) (U : Rules) (p y : Ledger I) (v : I → ℕ) (j : ℕ) where
  bill : Bill I Z
  enough : ∀ z, bill.draw z ≤ j*bank U w
  flow : ∀ i, y.pending i + bill.take i + bill.closed i =
    p.pending i + v i + bill.back i
  cost : bill.value P q w ≤ (y.paid-p.paid)*((n:ℝ)*w)+price U*bill.more

namespace Post
variable [Fintype I] [Fintype Z]

def skip (p : Ledger I) (j : ℕ) : Post Z P q n w U p p 0 j where
  bill := Bill.empty
  enough _ := Nat.zero_le _
  flow _ := by simp [Bill.empty]
  cost := by simp [Bill.more,Bill.empty,Bill.value,Bill.length,Bill.padding,
    Bill.debit,Bill.axes]

def join (a : Post Z P q n w U p y u j) (b : Post Z P q n w U y r v m) :
    Post Z P q n w U p r (u+v) (j+m) where
  bill := a.bill.join b.bill
  enough z := by
    rw [Nat.add_mul]
    exact Nat.add_le_add (a.enough z) (b.enough z)
  flow i := by
    simp only [Bill.join,Pi.add_apply]
    have := a.flow i
    have := b.flow i
    omega
  cost := by
    rw [Bill.join_value]
    refine (add_le_add a.cost b.cost).trans_eq ?_
    simp only [Bill.more,Bill.join,Nat.cast_add]
    ring

def pad (a : Post Z P q n w U p y u j) (h : j ≤ m) :
    Post Z P q n w U p y u m :=
  {a with enough := fun z => (a.enough z).trans (Nat.mul_le_mul_right _ h)}

end Post
end Traffic

end AtgCheck.TagRoute
