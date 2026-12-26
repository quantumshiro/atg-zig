import AtgCheck.RouteSlices

/-! Transfer all numeric hypotheses of Lemma 17.1 from original
alphabet sizes to the generated product basis. -/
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
variable [Fintype J] {M : ℝ}

def groupSize (b : Bool) :=
  ∑ i, if S.group i = b then bits (Fin (S.order i)) else 0

def nD := bits (S.controller false)
def N (A : Type) := bits (S.Store A)

structure Sizes (S : Space J K) (A : Type) (T : Labels (Letters r t)) (s c : ℝ) : Prop where
  memory : 1 ≤ S.N A
  controller : S.N A / s ≤ S.nD
  aux : bits (K × A) ≤ S.N A / s^2
  outputs : ((r+t:ℕ):ℝ) ≤ s^5
  first : Spaced s (1/3) (firstDates T)
  second : Spaced s (2/3) (lastDates T)
  payload : S.N A - c * S.nD ≤ (cluster T Sum.inl).weight + (cluster T Sum.inr).weight
  low : S.N A - (s^60)⁻¹ ≤ bits T.Endpoint
  high : bits T.Endpoint ≤ S.N A

structure Two (S : Space J K) (A : Type) (T : Labels (Letters r t)) (M s : ℝ) : Prop
    extends S.Sizes A T s (fraction M) where
  ratio : S.groupSize false ≤ M * S.nD
  early : S.groupSize true + S.groupSize false - fraction M * S.nD ≤
    (cluster T Sum.inl).weight

structure One (S : Space J K) (A : Type) (T : Labels (Letters r t)) (c s : ℝ) : Prop
    extends S.Sizes A T s c where
  none : IsEmpty J
  noA : r = 0

namespace Pick
variable {S} (p : Pick S)

lemma groups (b : Bool) : p.bank.groupBits b Radix.allBits = S.groupSize b := by
  refine sum_congr rfl fun i _ => ?_
  have eq : (p.bank.follower i).allBits = bits (Fin (S.order i)) := bits_congr (p.follow i)
  rw [eq]
  rfl

lemma controller (A : Type) : (p.bank.memory A).D = S.nD := bits_congr (p.control false)

variable [Fintype K] [Fintype A] [Nonempty K] [Nonempty A]

lemma size : (p.bank.memory A).total = S.N A :=
  p.bank.memory_size.symm.trans (bits_congr (p.store A))

lemma base (ok : S.Sizes A T s c) : p.bank.Assumptions A T s c := by
  refine ⟨ok.memory.trans_eq p.size.symm,?_,?_,ok.outputs,ok.first,ok.second,?_,?_,?_⟩
  · rw [p.size,p.controller]
    exact ok.controller
  · rw [p.size]
    exact ok.aux
  · rw [p.size,p.controller]
    exact ok.payload
  · rw [p.size]
    exact ok.low
  rw [p.size]
  exact ok.high

lemma both (ok : S.Two A T M s) : p.bank.Both A T M s := by
  refine ⟨p.base ok.toSizes,?_,?_⟩
  · rw [p.controller]
    exact (p.groups false).trans_le ok.ratio
  rw [p.controller]
  change p.bank.groupBits true _ + p.bank.groupBits false _ - _ ≤ _
  rw [p.groups,p.groups]
  exact ok.early

lemma only (ok : S.One A T c s) : p.bank.Alone A T c s := by
  have empty := ok.none
  refine ⟨p.base ok.toSizes,?_,?_,ok.noA⟩ <;> simp [Bank.memory,Bank.groupBits]

end Pick
end Space
end AtgCheck.Route
