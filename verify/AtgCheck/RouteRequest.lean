import AtgCheck.RouteSpace

/-! Exact read addresses on the original coordinates. A omits both
controllers and applies the two masks. B omits D and F and may mix
slots. For B alone the address has no follower value. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open Radix Event AtgCheck.Circuit
variable {K A V : Type}
open Bank
namespace Space
variable (S : Space J K) {r t : ℕ} {T : Labels (Letters r t)} {single : Bool}

abbrev E := ∀ i : {j // S.group j}, Fin (S.order i.val)
abbrev Key := S.Followers ⊕ S.controller true × Option S.E
abbrev Request (A : Type) := (K × A) × (K × A) × S.Key

def mask (b : K) (c : S.Controls) (d : S.Followers) : S.Followers :=
  fun i => d i + if S.group i then S.μ b (c true) i else S.ν b c i

def visible (single : Bool) (c : S.Controls) (d : S.Followers) : S.Key :=
  .inr (c true, if single then none else some (fun i => d i.val))

def key (single : Bool) (i : Letters r t) (x : S.Store A) : S.Key :=
  match i with
  | .inl _ => .inl (S.mask x.2.2.1 x.1 x.2.1)
  | .inr _ => S.visible single x.1 x.2.1

def sameSlot (i : Letters r t) (y x : K × A) : Prop :=
  match i with
  | .inl _ => y.1 = x.1
  | .inr _ => True

def request (single : Bool) (i : Letters r t) (y x : S.Store A) : Option (S.Request A) :=
  if y.1 = x.1 ∧ sameSlot i y.2.2 x.2.2 then
    if y.2.1 = x.2.1 then some (y.2.2,x.2.2,S.key single i x)
    else none
  else none

structure Read (single : Bool) (i : Letters r t) (R : Matrix (S.Store A) (S.Store A) ℂ) :
    Prop where
  fixed : ∀ y x, S.request single i y x = none → R y x = 0
  tied : ∀ y x v u, S.request single i y x = S.request single i v u → R y x = R v u

namespace Pick
variable {S} (p : Pick S)

lemma translated (x : p.bank.Store A) (n : ℕ) :
    p.followers ((p.bank.readF (.A n) (x.1,x.2.2)).report x.2.1) =
      S.mask x.2.2.1 (p.controls x.1) (p.followers x.2.1) := by
  rw [(p.bank.reportA ..).2]
  funext i
  change p.follow i (translation (if S.group i then _ else _) (x.2.1 i)) = _
  erw [follow,Radix.addition]
  cases g : S.group i <;>
    simp only [g,Bool.false_eq_true,if_true,if_false,mask,bank,follow,Equiv.apply_symm_apply]
  all_goals rfl

def report (single : Bool) (i : Letters r t) (c : p.bank.Controls)
    (d : p.bank.Followers) : S.Key :=
  match i with
  | .inl _ => .inl (p.followers d)
  | .inr _ => S.visible single (p.controls c) (p.followers d)

lemma key_report (single : Bool) (i : Letters r t) (x : p.bank.Store A) :
    p.report single i ((p.bank.readC (action single i)).report x.1)
      ((p.bank.readF (action single i) (x.1,x.2.2)).report x.2.1) =
    S.key single i (p.store A x) := by
  rcases i with i|i
  · exact congrArg Sum.inl (p.translated x _)
  simp only [report,key,visible]
  cases single
  · have h := p.bank.reportB x.1 x.2.1 x.2.2 i.val
    simp only [action,whenB,Bool.false_eq_true,if_false,h.2.2]
    apply congrArg Sum.inr
    refine Prod.ext (congrArg (p.control true) h.1) (congrArg some ?_)
    funext j
    change p.follow j.val (if S.group j.val then _ else _) = _
    erw [if_pos j.property]
    rfl
  simp only [action,whenB,if_true]
  apply congrArg Sum.inr
  refine Prod.ext ?_ rfl
  change p.control true ((p.bank.readC (.alone i.val)).report x.1 true) = _
  rw [p.bank.report]
  rfl

def table (single : Bool) (i : Letters r t) : p.bank.Table A (S.Request A) :=
  fun y x c d => (y,x,p.report single i c d)

lemma slot (single : Bool) (i : Letters r t) (y x : K × A) :
    (action single i).allowed y x = sameSlot i y x := by
  rcases i with _|_ <;> cases single <;> rfl

theorem raw_address [Fintype J] (single : Bool) (i : Letters r t) (y x : p.bank.Store A) :
    p.bank.address (action single i) (p.table single i) y x =
      S.request single i (p.store A y) (p.store A x) := by
  unfold Bank.address request
  have c : (p.store A y).1 = (p.store A x).1 ↔ y.1 = x.1 :=
    p.controls.injective.eq_iff
  have f : (p.store A y).2.1 = (p.store A x).2.1 ↔ y.2.1 = x.2.1 :=
    p.followers.injective.eq_iff
  simp only [c,f,slot,table,key_report]
  split_ifs <;> first | rfl | contradiction

end Pick
end Space
end AtgCheck.Route
