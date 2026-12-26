import AtgCheck.RouteSizeChecks

/-! Match compressed dimensions to the original circuit. Only
equalities about the bit accounting and the prescribed abscissas
are required. Both the prime and the step-count bounds are derived. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open Radix Event AtgCheck.Circuit
variable {K A V : Type}
open Bank
namespace Dyadic
variable {r t : ℕ} {T : Labels (Letters r t)} {S : Space J K} {H : ℝ}
variable [Fintype J]

structure Matches (z : Size) (S : Space J K) (A : Type) (T : Labels (Letters r t)) : Prop where
  countA : r = z.r
  countB : t = z.t
  factors : Fintype.card J = z.level.m
  C : bits (S.controller true) = z.C
  D : bits (S.controller false) = z.D
  E : S.groupSize true = z.E
  F : S.groupSize false = z.F
  orders : ∀ i, ∃ d : ℕ, S.order i = 2^d
  aux : bits (K × A) = z.aux
  payloadA : (cluster T Sum.inl).weight = z.bA
  payloadB : (cluster T Sum.inr).weight = z.bB
  shared : bits T.shared = z.shared
  posA : firstDates T = evenly r z.level.scale (1/3)
  posB : lastDates T = evenly t z.level.scale (2/3)

namespace Matches
variable {z : Size} (h : Matches z S A T) {price : Ratio}

include h

omit h in
lemma groups : S.groupSize true + S.groupSize false = ∑ i, bits (Fin (S.order i)) := by
  rw [Space.groupSize,Space.groupSize,← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases S.group i <;> simp

lemma endpoint : bits T.Endpoint = z.shared + (z.bA:ℝ) + z.bB := by
  have sum : T.cluster.weight =
      (cluster T Sum.inl).weight + (cluster T Sum.inr).weight := by
    unfold Cluster.weight
    rw [Fintype.sum_sum_type]
    rfl
  rw [T.weight,sum,h.shared,h.payloadA,h.payloadB,add_assoc]

lemma growth (ok : z.level.Good) :
    S.Growth z.level.parameter z.level.a z.level.e 1 z.level.scale := by
  have small : 0 < z.level.j := Nat.lt_of_lt_of_le (by decide) ok.1
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [Level.parameter,Nat.cast_pow,Nat.cast_ofNat]
    exact le_trans (by norm_num)
      (pow_le_pow_right₀ (show 1 ≤ (2:ℝ) by norm_num) ok.1)
  · rw [Level.scale,Level.parameter,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) ok.2.2.2
  · rw [h.factors,Level.parameter,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
    exact_mod_cast ok.2.2.1
  · intro i
    rw [pow_one,Level.parameter]
    cases i
    · rw [bits_power _ h.D]
      exact prime _ _ small
    rw [bits_power _ h.C]
    exact prime _ _ small
  intro i
  obtain ⟨d,e⟩ := h.orders i
  rw [pow_one,Level.parameter,e]
  exact prime _ _ small

variable [Fintype K] [Fintype A] [Nonempty K] [Nonempty A]

lemma memory : S.N A = z.N := by
  have : Nonempty S.Followers := ⟨fun i => ⟨0,S.pos i⟩⟩
  unfold Space.N Space.Store
  rw [bits_prod,bits_prod,bits_pi,bits_pi,Fintype.sum_bool,← groups (S:=S)]
  simp only [h.C,h.D,h.E,h.F,h.aux,Size.N,Nat.cast_add,add_assoc]

lemma basic (ok : z.Basic price) (pd : 0 < price.den) :
    S.Sizes A T z.level.scale price.val := by
  obtain ⟨good,hn,size,aux,fixed,count,_,pay⟩ := ok
  have big := z.level.large good
  have pos : 0 < z.level.scale := by linarith
  have endpoint : bits T.Endpoint = S.N A := by
    rw [h.endpoint,h.memory,← fixed]
    push_cast
    rfl
  have outs : ((r+t:ℕ):ℝ) ≤ z.level.scale ^ 5 := by
    rw [h.countA,h.countB,Level.scale,← pow_mul,Nat.mul_comm z.level.k]
    exact_mod_cast count
  refine ⟨?_,?_,?_,outs,?_,?_,?_,?_,endpoint.le⟩
  · rw [h.memory]
    exact_mod_cast hn
  · rw [h.memory,Space.nD,h.D,div_le_iff₀ pos,Level.scale]
    exact_mod_cast size
  · rw [h.aux,h.memory,le_div_iff₀ (by positivity),Level.scale,← pow_mul,Nat.mul_comm z.level.k]
    exact_mod_cast aux
  · rw [h.posA]
    exact enough _ big ((Nat.cast_le.mpr (Nat.le_add_right r t)).trans outs)
  · rw [h.posB]
    exact enough _ big ((Nat.cast_le.mpr (Nat.le_add_left t r)).trans outs)
  · rw [h.memory,Space.nD,h.D,h.payloadA,h.payloadB,← Nat.cast_add]
    exact price.shortfall pd pay
  rw [endpoint]
  exact sub_le_self _ (by positivity)

lemma two {M : Ratio} (ok : z.Two M) :
    S.Two A T M.val z.level.scale := by
  obtain ⟨dp,large,core,_,ratio,early⟩ := ok
  have pp := dp.trans_le large
  have pd : 0 < M.budget.den := Nat.mul_pos (by decide) pp
  have eq := (M.bounds dp large).2
  refine ⟨eq ▸ h.basic core pd,?_,?_⟩
  · rw [h.F,Space.nD,h.D,Ratio.val,div_mul_eq_mul_div,
      le_div_iff₀ (by exact_mod_cast dp : (0:ℝ)<M.den)]
    exact_mod_cast ratio
  rw [h.E,h.F,h.payloadA,Space.nD,h.D,← eq,← Nat.cast_add]
  exact M.budget.shortfall pd early

lemma one {c : Ratio} (ok : z.One c) :
    S.One A T c.val z.level.scale := by
  obtain ⟨pos,small,base,_,zero,none⟩ := ok
  exact ⟨h.basic base (pos.trans small),Fintype.card_eq_zero_iff.mp (h.factors.trans none),
    h.countA.trans zero⟩

end Matches
end Dyadic
end AtgCheck.Route
