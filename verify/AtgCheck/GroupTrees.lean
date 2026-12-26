import AtgCheck.XorRegions

/-! Counting the vertices used by two binary trees, the group and
degree padding. A terminal bundle attaches without another vertex. -/
namespace AtgCheck.Repack.Stripe
open Finset
open scoped Classical
variable {x y a b d : ℕ}

structure Branches (d : ℕ) where
  a : ℕ
  b : ℕ
  displacement : ℕ
  group : ℕ
  anchors : Finset ℕ
  ratio : 2^a ≤ 4*d*2^b
  together : ∀ i ∈ anchors, i/2^a=group
  separate : Set.InjOn (fun i => (i ^^^ displacement)/2^b) ↑anchors

def count (f : Fin d → Branches d) := ∑ i, (f i).anchors.card

lemma degree (hd : 1≤d) (f : Fin d → Branches d) : count f ≤ 4*d*d := by
  have h (i) : (f i).anchors.card ≤ 4*d :=
    leaves (f i).displacement (f i).group hd (f i).ratio (f i).together (f i).separate
  simpa only [count,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]
    using sum_le_sum (s:=univ) (fun i _ => h i)

inductive Tree
  | leaf
  | fork (x y : Tree)

def Tree.terminals : Tree → ℕ
  | leaf => 1
  | fork x y => x.terminals + y.terminals

def Tree.forks : Tree → ℕ
  | leaf => 0
  | fork x y => 1+x.forks+y.forks

theorem Tree.exact (t : Tree) : t.forks+1=t.terminals := by
  induction t with
  | leaf => rfl
  | fork x y h g =>
    rw [forks,terminals,← h,← g]
    omega

def ends (s : Option Tree) := (s.map Tree.terminals).getD 0
def added (s : Option Tree) := (s.map Tree.forks).getD 0

theorem extra (s : Option Tree) : added s ≤ ends s := by
  cases s with
  | none => exact le_rfl
  | some t => exact (Nat.le_succ _).trans_eq t.exact

def copies (d : ℕ) := 3*(1+8*d*d)

theorem trees (hd : 1≤d) (f g : Fin d → Branches d) (x y : Option Tree)
    (hf : ends x=count f) (hg : ends y=count g) {pad : ℕ}
    (bound : pad ≤ 2*(1+added x+added y)) :
    1+added x+added y+pad ≤ copies d := by
  have u := (extra x).trans (hf.le.trans (degree hd f))
  have v := (extra y).trans (hg.le.trans (degree hd g))
  unfold copies
  linarith

end AtgCheck.Repack.Stripe
