import AtgCheck.FeedbackJobs

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

namespace Balance

namespace Jobs
open Relay Messages
variable {I : Type} {k T R Q : ℕ} [Fintype I]
variable (j : Jobs I k T R) (a : I → Fin T) (f : Fin k → Assignment (RailID T R) T R)

def full (Q : ℕ) : Matrix T := fun u v =>
  group j.links a u v + ∑ d, send Q (j.old a d) (after (f d)) u v

theorem exact (u : Fin T) :
    incident (j.full a f Q) u = (∑ i ∈ set a u, loadAt j.links i) +
      ∑ d, 2*Q*moved (j.old a d) (f d) u := by
  rw [←coalesce]
  simp only [incident,full,sum_add_distrib]
  rw [sum_comm (f:=fun v d => send Q (j.old a d) (after (f d)) u v),
    sum_comm (f:=fun v d => send Q (j.old a d) (after (f d)) v u)]
  simp only [← Relay.count,incident,sum_add_distrib]
  ac_rfl

variable {ρ slack : ℝ}

def Even (Q : ℕ) (ρ slack : ℝ) :=
  ∀ u d, |(∑ i ∈ set a u, (j.coord Q i d:ℝ)) - mean T (fun i => j.coord Q i d)|
    ≤ ρ*mean T (fun i => j.coord Q i d) + slack

variable [NeZero T] {a f j}

theorem relayed (ok : j.assigned a f) (fair : j.Even a Q ρ slack) (u : Fin T) :
    (∑ d, 2*(Q:ℝ)*moved (j.old a d) (f d) u) ≤ 2*k*(ρ*(R*Q)+slack) := by
  have h (d : Fin k) (_ : d ∈ univ) :
      2*(Q:ℝ)*moved (j.old a d) (f d) u ≤ 2*(ρ*(R*Q)+slack) := by
    rw [mul_assoc,mul_comm (Q:ℝ),j.difference ok u d]
    have k' := fair u (.inl d)
    rw [j.rail_mean] at k'
    exact mul_le_mul_of_nonneg_left k' (by norm_num)
  apply (sum_le_sum h).trans_eq
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem original (fair : j.Even a Q ρ slack) {m : ℕ}
    (total : 64*(∑ i, ∑ z, j.links i z) ≤ m) (hρ : ρ ≤ 1) (u : Fin T) :
    ∑ i ∈ set a u, (loadAt j.links i:ℝ) ≤ m/(16*(T:ℝ)) + slack := by
  have cap : mean T (fun i => (loadAt j.links i:ℝ)) ≤ m/(32*(T:ℝ)) := by
    have pos : 0 < (T:ℝ) := Nat.cast_pos.mpr (NeZero.pos T)
    rw [mean,←Nat.cast_sum,Messages.balance,div_le_div_iff₀ pos (by positivity)]
    have t : 64*(↑(∑ i, ∑ z, j.links i z):ℝ) ≤ m := by exact_mod_cast total
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_right t pos.le]
  have r := (abs_le.mp (fair u (.inr (.inr false)))).2
  let z := mean T (fun i => (loadAt j.links i:ℝ))
  change (∑ i ∈ set a u, (loadAt j.links i:ℝ))-z ≤ ρ*z+slack at r
  have pos : 0 ≤ z := by unfold z mean; positivity
  rw [show (m:ℝ)/(16*T) = 2*(m/(32*(T:ℝ))) by ring]
  linarith only [r,mul_le_mul_of_nonneg_right hρ pos,show z ≤ _ from cap]

theorem combined (ok : j.assigned a f) (fair : j.Even a Q ρ slack) {m : ℕ}
    (total : 64*(∑ i, ∑ z, j.links i z) ≤ m) (hρ : ρ ≤ 1)
    (links : 2*(k:ℝ)*(ρ*(R*Q)+slack) ≤ m/(16*(T:ℝ))) (small : slack ≤ m/(16*(T:ℝ)))
    (u : Fin T) : incident (j.full a f Q) u*T ≤ m := by
  have pos : 0 < (T:ℝ) := Nat.cast_pos.mpr (NeZero.pos T)
  rw [exact]
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_sum,Nat.cast_sum]
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  rw [←le_div_iff₀ pos,show (m:ℝ)/T = 16*(m/(16*(T:ℝ))) by ring]
  linarith only [original fair total hρ u,(relayed ok fair u).trans links,small,
    show (0:ℝ) ≤ m/(16*T) by positivity]

end Jobs
end Balance
end AtgCheck.Feedback
