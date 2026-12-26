import AtgCheck.RouteOriginal

/-! Tie one variable per actual read address. The factors of a
correction are chosen in the original coordinates before reindexing.
Each resulting step computes the specified projected matrix entry. -/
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

namespace Presentation
variable {S} (D : Presentation S A T) [Fintype J] [Fintype K] [Fintype A] (p : Pick S)

def atom (i : Letters r t) (q : S.Request A) : D.Variables := .inr (.inr (.inl (i,q)))

def script (single : Bool) : Script p.bank A D.Variables T where
  input u x := .inl (p.store A u,x)
  out x u := .inr (.inl (x,p.store A u))
  table i y x c d := D.atom i (p.table single i y x c d)
  rank i := (D.correction i).rank
  left i u v := .inr (.inr (.inr (.inl ⟨i,p.store A u,v⟩)))
  right i u v := .inr (.inr (.inr (.inr ⟨i,u,p.store A v⟩)))
  project := D.project

lemma small {H : ℝ} (b : D.Bounds s H) (single : Bool) :
    (D.script p single).Small s := by
  intro i
  change ((D.correction i).rank:ℝ) ≤ _
  rw [allowance,Fintype.card_congr (p.store A)]
  exact b.rank _

lemma indexed_read (i : Letters r t) (u v : p.bank.Store A) :
    ((D.script p single).gate single i).read u v =
      (S.request single i (p.store A u) (p.store A v)).map (D.atom i) := by
  rw [← p.raw_address]
  simp only [Script.gate,script,Bank.address]
  split_ifs <;> rfl

lemma block (h : D.Rules single) (i : Letters r t) (u v : p.bank.Store A) :
    ((D.script p single).gate single i).block (D.assigned single) u v =
      D.read i (p.store A u) (p.store A v) := by
  rw [Gate.block,D.indexed_read]
  cases eq : S.request single i (p.store A u) (p.store A v) with
  | none => exact ((h i).fixed _ _ eq).symm
  | some q => exact D.by_key h i _ _ q eq

lemma correction_entry (single : Bool) (i : Letters r t) (u v : p.bank.Store A) :
    ((D.script p single).gate single i).extra (D.assigned single) u v =
      D.correction i (p.store A u) (p.store A v) := by
  let F := AtgCheck.Circuit.factors (D.correction i)
  have eq := congrArg (fun R => R (p.store A u) (p.store A v)) F.product
  exact eq

lemma factor (h : D.Rules single) (x : T.Entry) (i : Letters r t) (u v : p.bank.Store A) :
    ((D.script p single).gate single i).step (D.assigned single) x u v =
      D.factors (T.recorded x) i (p.store A u) (p.store A v) := by
  rw [Gate.step,Matrix.of_apply,D.block p h,D.correction_entry,D.factor_entry]
  simp only [Script.gate,script]
  by_cases yes : T.recorded x i = D.project i u.2.2.2
  · erw [if_pos (decide_eq_true yes),if_pos (show T.recorded x i =
      D.project i (p.store A u).2.2.2 from yes)]
  erw [if_neg (fun h => yes (of_decide_eq_true h)),
    if_neg (show ¬T.recorded x i = D.project i (p.store A u).2.2.2 from yes)]

end Presentation
end Space
end AtgCheck.Route
