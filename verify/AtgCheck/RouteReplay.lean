import AtgCheck.RouteSizeMatch

/-! Exact certificate replay for circuit.scale. The numeric checks
imply all finite size, spacing, prime, split and rank hypotheses.
Matrix entries need only obey the indicated access and norm rules
and the advertised rank ceiling before projection. -/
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

namespace Size
variable (z : Size)

def ceiling := match z.peak with
  | none => 0
  | some k => 2^k

lemma rank_limit (h : z.rankOK) :
    z.ceiling * (2^z.level.k)^3000 ≤ 2^z.N := by
  unfold rankOK at h
  unfold ceiling
  cases e : z.peak with
  | none => simp
  | some k =>
    rw [e] at h
    dsimp only at h ⊢
    rw [← pow_mul,← pow_add,Nat.mul_comm z.level.k]
    exact Nat.pow_le_pow_right (by decide) h

end Size

variable [Fintype J] [Fintype K] [Fintype A]
variable {z : Size} {D : S.Presentation A T}

structure Entries (z : Size) (D : S.Presentation A T) (H : ℝ) : Prop where
  scale : 1 ≤ H
  input : Bounded D.input H
  out : Bounded D.out H
  read : ∀ i, Bounded (D.read i) H
  correction : ∀ i, Bounded (D.correction i) H
  rank : ∀ i, (D.correction i).rank ≤ z.ceiling

variable [Nonempty K] [Nonempty A]

theorem Entries.bounds (h : Matches z S A T) (e : Entries z D H) (safe : z.rankOK) :
    D.Bounds z.level.scale H := by
  refine ⟨e.scale,e.input,e.out,e.read,e.correction,?_⟩
  intro i
  have : Nonempty S.Followers := ⟨fun j => ⟨0,S.pos j⟩⟩
  have dim : Fintype.card (S.Store A) = 2^z.N := bits_power _ h.memory
  rw [allowance,dim,Level.scale,le_mul_inv_iff₀ (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right _ (e.rank i)).trans (z.rank_limit safe)

theorem two {M : Ratio} (ok : z.Two M) (h : Matches z S A T)
    (read : D.Rules false) (e : Entries z D H) :
    D.Certified z.level.scale H := by
  have good := ok.2.2.1.1
  have safe := ok.2.2.1.2.2.2.2.2.2.1
  have sizes := h.two ok
  obtain ⟨dp,large,_,ready,_,_⟩ := ok
  obtain ⟨bound,eq⟩ := M.bounds dp large
  have pos : 0 < M.budget.den := Nat.mul_pos (by decide) (dp.trans_le large)
  have limits := z.level.threshold pos ready J h.factors
  rw [eq,← h.D] at limits
  exact D.two_phase (z.level.large good) bound limits.1
    sizes read (e.bounds h safe) (h.growth good) limits.2

theorem only {c : Ratio} (ok : z.One c) (h : Matches z S A T)
    (read : D.Rules true) (e : Entries z D H) :
    D.Certified z.level.scale H := by
  have good := ok.2.2.1.1
  have safe := ok.2.2.1.2.2.2.2.2.2.1
  have sizes := h.one ok
  obtain ⟨p,small,_,ready,_,_⟩ := ok
  have pos : 0 < c.rest.den := Nat.mul_pos (by decide) (p.trans small)
  have limits := z.level.threshold pos ready J h.factors
  rw [(c.remaining small).2,← h.D] at limits
  exact D.one_phase (z.level.large good) limits.1
    sizes read (e.bounds h safe) (h.growth good) limits.2

omit [Fintype K] [Fintype A] [Nonempty K] [Nonempty A] in
lemma Matches.degree_bound (h : Matches z S A T) :
    2*(r+t)+2 = z.degree := by
  rw [h.countA,h.countB,Size.degree,Size.count]
  omega

lemma Matches.mass_bound (h : Matches z S A T) :
    Real.logb 2 (1 + mass (Fintype.card (S.Store A)) (r+t)) ≤ z.logMass := by
  have : Nonempty S.Followers := ⟨fun j => ⟨0,S.pos j⟩⟩
  apply (mass_bits _ _).trans
  change 2*(_+1) * (S.N A+1) ≤ _
  rw [h.memory,h.countA,h.countB,Size.logMass,Size.degree,Size.count]
  push_cast
  exact le_rfl

end Dyadic
end AtgCheck.Route
