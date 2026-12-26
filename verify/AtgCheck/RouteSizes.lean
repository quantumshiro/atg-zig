import AtgCheck.RouteExecution
import AtgCheck.RouteTimeline
import AtgCheck.RouteFamily

/-! The sizes in (17.3) and the total error from half splits,
computed directly on the circuit's product basis. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open Radix Event AtgCheck.Circuit
variable {K A V : Type}

namespace Radix
variable (D : Radix)
instance letters : Nonempty D.Label := ⟨D.unshifted⟩

def allBits := bits D.Label
def routed := bits (Fin D.u × Fin D.h)
def straightBits := bits (Fin D.w)

lemma straight_price : D.straightBits = D.allBits - D.routed := by
  have : Nonempty (Fin D.u × Fin D.h) := ⟨(D.distribute D.unshifted).1⟩
  have : Nonempty (Fin D.w) := ⟨(D.distribute D.unshifted).2⟩
  have split : D.allBits = D.routed + D.straightBits := by
    rw [allBits,routed,straightBits,← bits_prod,bits_eq,bits_eq,
      Fintype.card_congr D.distribute]
  exact eq_sub_of_add_eq' split.symm

lemma excess : D.routed = D.allBits/2 + D.extra := detour_price

end Radix

namespace Bank
variable (B : Bank J K) [Fintype J]

def groupBits (b : Bool) (f : Radix → ℝ) :=
  ∑ i, if B.group i = b then f (B.follower i) else 0

lemma combined (f : Radix → ℝ) :
    B.groupBits true f + B.groupBits false f = ∑ i, f (B.follower i) := by
  rw [groupBits,groupBits,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases B.group i <;> simp

lemma group_nn (b : Bool) {f : Radix → ℝ} (h : ∀ i, 0 ≤ f (B.follower i)) :
    0 ≤ B.groupBits b f :=
  sum_nonneg fun i _ => by split <;> first | exact h i | exact le_rfl

def memory (A : Type) : Load where
  C := (B.controller true).allBits
  D := (B.controller false).allBits
  E := B.groupBits true Radix.allBits
  F := B.groupBits false Radix.allBits
  aux := bits (K × A)
  nnC := bits_nonneg _
  nnD := bits_nonneg _
  nnE := B.group_nn _ (fun _ => bits_nonneg _)
  nnF := B.group_nn _ (fun _ => bits_nonneg _)
  nnAux := bits_nonneg _

def detours (A : Type) : Load where
  C := (B.controller true).routed
  D := (B.controller false).routed
  E := B.groupBits true Radix.routed
  F := B.groupBits false Radix.routed
  aux := bits (K × A)
  nnC := bits_nonneg _
  nnD := bits_nonneg _
  nnE := B.group_nn _ (fun _ => bits_nonneg _)
  nnF := B.group_nn _ (fun _ => bits_nonneg _)
  nnAux := bits_nonneg _

theorem memory_size [Fintype K] [Fintype A] [Nonempty K] [Nonempty A] :
    bits (B.Store A) = (B.memory A).total := by
  have : Nonempty B.Controls := ⟨fun i => (B.controller i).unshifted⟩
  have : Nonempty B.Followers := ⟨fun i => (B.follower i).unshifted⟩
  rw [bits_prod,bits_prod,bits_pi,bits_pi,Fintype.sum_bool]
  change (B.controller true).allBits + (B.controller false).allBits +
    ((∑ i, (B.follower i).allBits) + bits (K × A)) = _
  rw [← B.combined]
  simp only [memory,Load.total,add_assoc]

lemma over (b : Bool) :
    B.groupBits b Radix.routed - B.groupBits b Radix.allBits / 2 =
      B.groupBits b Radix.extra := by
  simp only [groupBits,Finset.sum_div,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  split
  · rw [Radix.excess]
    ring
  ring

theorem discrepancy_bound (A : Type) {t : ℝ}
    (hc : ∀ i, 0 ≤ (B.controller i).extra ∧ (B.controller i).extra ≤ t)
    (hf : ∀ i, 0 ≤ (B.follower i).extra ∧ (B.follower i).extra ≤ t) :
    discrepancy (B.memory A) (B.detours A) ≤ ((Fintype.card J:ℝ)+2)*t := by
  have s : (∑ i, (B.follower i).extra) ≤ Fintype.card J*t :=
    (sum_le_sum (s:=univ) fun i _ => (hf i).2).trans_eq (by simp)
  have nn := B.group_nn (f:=Radix.extra) (h:=fun i => (hf i).1)
  simp only [discrepancy,memory,detours,over,Radix.excess,add_sub_cancel_left]
  rw [abs_of_nonneg (hc true).1,abs_of_nonneg (hc false).1,
    abs_of_nonneg (nn true),abs_of_nonneg (nn false)]
  linarith only [s,B.combined Radix.extra,(hc true).2,(hc false).2]

theorem discrepancy_log (A : Type) {J₀ p q : ℕ} (hj : 0 < J₀)
    (hc : ∀ i, Chosen (J₀^p) (J₀^q) (B.controller i))
    (hf : ∀ i, Chosen (J₀^p) (J₀^q) (B.follower i)) :
    discrepancy (B.memory A) (B.detours A) ≤
      ((Fintype.card J:ℝ)+2) * ((2*p+3/2*q) * Real.logb 2 J₀) :=
  B.discrepancy_bound A (fun i => ⟨(hc i).nn,(hc i).log_error hj⟩)
    (fun i => ⟨(hf i).nn,(hf i).log_error hj⟩)

end Bank
end AtgCheck.Route
