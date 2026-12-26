import AtgCheck.RouteSizes

/-! The five paths of Figure 5, assigned to actual memory factors.
For phase B alone, both parts of D stay on the chord. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open Radix Event AtgCheck.Circuit
variable {K A V : Type}

structure Drawing where
  η : ℝ
  δ : ℝ
  last : ℝ
  single : Bool
  positive : 0 ≤ δ
  small : δ ≤ 1/32
  beginA : 1/3 ≤ last
  endA : last ≤ 1/3+1/12

namespace Bank
variable (B : Bank J K) (P : Drawing)

def tracks : Tracks (Cell J)
  | none => if P.single then Track.viaB P.η else Track.viaAux P.η P.δ P.last
  | some (false,_) => Track.direct P.η
  | some (true,.inl true) => Track.viaB P.η
  | some (true,.inl false) => if P.single then Track.direct P.η else Track.viaD P.η P.δ
  | some (true,.inr i) =>
    if P.single then Track.direct P.η else if B.group i then Track.viaA P.η
    else Track.viaF P.η P.δ P.last

def unitCost : Cell J → ℝ
  | none => if P.single then costB P.η else costAux P.η P.δ P.last
  | some (false,_) => 1
  | some (true,.inl true) => if P.single then costB P.η else costC P.η P.δ
  | some (true,.inl false) => if P.single then 1 else costD P.η P.δ
  | some (true,.inr i) =>
    if P.single then 1 else if B.group i then costE P.η else costF P.η P.δ P.last

theorem priced : ValidTracks (B.tracks P) P.η (B.unitCost P) := by
  rintro (_|⟨b,i⟩)
  · cases h : P.single <;> simp only [tracks,unitCost,h,Bool.false_eq_true,if_true,if_false]
    · exact Track.charge_Aux P.positive P.small P.beginA P.endA
    exact Track.charge_B
  cases b
  · exact Track.charge_direct
  rcases i with (_|_)|j
  · cases h : P.single <;> simp only [tracks,unitCost,h,Bool.false_eq_true,if_true,if_false]
    · exact Track.charge_D P.positive P.small
    exact Track.charge_direct
  · cases h : P.single <;> simp only [tracks,unitCost,h,Bool.false_eq_true,if_true,if_false]
    · exact Track.charge_C
    exact Track.charge_B
  cases h : P.single <;> simp only [tracks,unitCost,h,Bool.false_eq_true,if_true,if_false]
  · split
    · exact Track.charge_E
    exact Track.charge_F P.positive P.small P.beginA P.endA
  exact Track.charge_direct

variable [Fintype J] [Fintype K] [Fintype A]

lemma charges (A : Type) [Fintype A] :
    Event.total (B.ports A) (B.unitCost P) =
      B.unitCost P none * bits (K × A) +
       ∑ i, (B.unitCost P (some (true,i)) * (B.radix i).routed +
         ((B.radix i).allBits - (B.radix i).routed)) := by
  unfold Event.total
  rw [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,← Finset.sum_add_distrib]
  apply congrArg (fun a : ℝ => B.unitCost P none * bits (K × A) + a)
  refine sum_congr rfl fun i _ => ?_
  change _ * (B.radix i).routed + 1 * (B.radix i).straightBits = _
  rw [one_mul,Radix.straight_price]

omit [Fintype K] [Fintype A] in
lemma follower_charge (h : P.single = false) :
    (∑ i : J, (B.unitCost P (some (true,.inr i)) * (B.follower i).routed +
      ((B.follower i).allBits - (B.follower i).routed))) =
      B.groupBits true Radix.allBits - B.groupBits true Radix.routed +
      B.groupBits true Radix.routed * costE P.η +
      (B.groupBits false Radix.allBits - B.groupBits false Radix.routed +
       B.groupBits false Radix.routed * costF P.η P.δ P.last) := by
  simp only [groupBits,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases g : B.group i <;> simp [unitCost,h,g] <;> ring

omit [Fintype K] [Fintype A] in
lemma no_followers (h : P.single = true) :
    (∑ i : J, (B.unitCost P (some (true,.inr i)) * (B.follower i).routed +
      ((B.follower i).allBits - (B.follower i).routed))) =
      B.groupBits true Radix.allBits + B.groupBits false Radix.allBits := by
  rw [B.combined]
  refine sum_congr rfl fun i _ => ?_
  simp [unitCost,h]

theorem all_charge (h : P.single = false) :
    Event.total (B.ports A) (B.unitCost P) =
      length (B.memory A) (B.detours A) P.η P.δ P.last := by
  rw [B.charges,Fintype.sum_sum_type,Fintype.sum_bool]
  simp only [radix,Sum.elim_inl,Sum.elim_inr]
  rw [B.follower_charge P h]
  simp only [length,memory,detours,unitCost,h,Bool.false_eq_true,if_false]
  ring

theorem only_charge (h : P.single = true) (e : (B.memory A).E = 0) (f : (B.memory A).F = 0) :
    Event.total (B.ports A) (B.unitCost P) = lengthB (B.memory A) (B.detours A) P.η := by
  rw [B.charges,Fintype.sum_sum_type,Fintype.sum_bool]
  simp only [radix,Sum.elim_inl,Sum.elim_inr]
  rw [B.no_followers P h]
  simp only [lengthB,memory,detours,unitCost,h,if_true] at e f ⊢
  linarith

end Bank
end AtgCheck.Route
