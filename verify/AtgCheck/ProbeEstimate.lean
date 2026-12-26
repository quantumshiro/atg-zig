import AtgCheck.ProbeBilling
import AtgCheck.ProbeBuilt

/-! The scan and mask-update budgets are linear in the total list length. The first prohibition of a color is unique in its own block. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

namespace Masks
variable {D n r d g : ℕ}

open Ribbon Colors
variable {R B : Type} [Fintype R]

variable (F : Advice D n) (u w : R → Fin (space D)) (f g : R → B) (c : R → Fin D)

omit [Fintype R] in
lemma key_left : consistent u (key u w) := by
  intro i j e
  exact congrArg Prod.fst ((pair D).injective e)

omit [Fintype R] in
lemma key_right : consistent w (key u w) := by
  intro i j e
  exact congrArg (Prod.snd (α:=Fin (D^2))) ((pair D).injective e)

variable [Fintype B] [LinearOrder R]

lemma charged (hf : occupied f u) (hg : occupied g w) :
    D*(scans F f (key u w) c g).card ≤ 2 * (Fintype.card B * space D) := by
  have h := (card_le_card (included F f (key u w) c g)).trans ((card_union_le ..).trans
    (Nat.add_le_add (all_blocks F f _ _ c hf (key_left u w))
      (all_blocks F g _ _ c hg (key_right u w))))
  exact (Nat.mul_le_mul_left _ h).trans_eq (by unfold space;ring)

omit [Fintype B] in
lemma one_update {b : B} {d : Fin D} {i j : R}
    (a : f i=b) (z : f j=b) (m : c i=d) (p : c j=d)
    (hi : (before f c i).card+1=quota D) (hj : (before f c j).card+1=quota D) : i=j := by
  rcases lt_trichotomy i j with lt|e|gt
  · have := before_lt (a.trans z.symm) (m.trans p.symm) lt
    omega
  · exact e
  · have := before_lt (z.trans a.symm) (p.trans m.symm) gt
    omega

def occurrence (d : Fin D) :=
  univ.filter fun p : Fin (D^4) × Fin (2*n) => F.table p.1 p.2 = d

lemma occurrences : ∑ d, (occurrence F d).card = D^4*(2*n) := by
  unfold occurrence
  rw [sum_card_fiberwise_eq_card_filter]
  simp

lemma sizes (r : ℕ) :
    (2^r)^4*(2*Masks.span r) ≤ 32*space (2^r) := by
  have v : r+1 ≤ (2:ℕ)^r := Nat.lt_two_pow_self
  unfold Masks.span space
  have e := Nat.mul_le_mul_left ((2^r)^4) v
  have z : ((2:ℕ)^r)^4 * 2^r ≤ (2^r)^9 := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by positivity) (by decide)
  linarith [e.trans z]

def work := Fintype.card R + D*(scans F f (key u w) c g).card +
   2*Fintype.card B*(D^4+∑ d, (occurrence F d).card)

theorem linear (e : D = 2^r) (hn : Fintype.card R ≤ Fintype.card B * space D)
    (hf : occupied f u) (hg : occupied g w) (t : n = Masks.span r) :
    work F u w f g c ≤ 69 * (Fintype.card B * space D) := by
  have p : 0 < D := by rw [e];positivity
  subst n
  rw [work,occurrences]
  have h : D^4+D^4*(2*Masks.span r) ≤ 33*space D := by
    have v : D^4 ≤ space D := Nat.pow_le_pow_right p (by decide)
    rw [e] at v ⊢
    linarith [sizes r]
  linarith [charged F u w f g c hf hg,Nat.mul_le_mul_left (2*Fintype.card B) h]

end Masks

end AtgCheck.Probe
