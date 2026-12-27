import AtgCheck.TagRouteFees
import AtgCheck.TagRouteExpense

/-! A local encoding per cell and history suffices for the entire signed substitution step, even when a grouped cut coefficient is larger than one. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Digit
open Templates Substitution
variable {p : Parameters}

namespace Stage.Action
variable [Fintype I] {Y : I → Type} {S : Stage p Y l} (A : S.Action)
  {m g w j d b : ℕ}

def Buffered (d : ℕ) :=
  ∀ i (h : S.Hist i) (x : Y i), (∑ a, |((A.atCell i h).sign a x:ℝ)|) ≤ (2:ℝ)^d

lemma buffers (enc : ∀ i (h : S.Hist i) (x : Y i),
    Encoding (A.atCell i h).Cut (fun a => (A.atCell i h).sign a x) d) :
    A.Buffered d := by
  intro i h x
  simpa only [Real.rpow_natCast] using (enc i h x).budget le_rfl

lemma mass (ok : A.Buffered d) (x : ∀ i, Y i) (h : S.Plan) :
    (∑ a : (A.batch h).Cut, |(A.data ⟨h,a⟩ x:ℝ)|) ≤ (2:ℝ)^(Fintype.card I*d) := by
  by_cases e : (S.tally h).accepts p
  · simp only [data,e,if_true,Batch.sign,Int.cast_prod,Finset.abs_prod]
    rw [← Fintype.prod_sum (fun i (a : ((A.batch h).socket i).Cut) =>
      |(((A.batch h).socket i).sign a (x i):ℝ)|)]
    have a := prod_le_prod (s:=univ)
      (fun i _ => sum_nonneg (fun _ _ => abs_nonneg _))
      (fun i _ => ok i (h i) (x i))
    rw [prod_const,card_univ,← pow_mul,Nat.mul_comm d] at a
    exact a
  simp only [data,e,if_false,Int.cast_zero,abs_zero,sum_const_zero]
  positivity

lemma all (ok : A.Buffered d) (hist : ∀ i, Fintype.card (S.Hist i) ≤ 2^m)
    (x : ∀ i, Y i) : (∑ a, |(A.data a x:ℝ)|) ≤ (2:ℝ)^(Fintype.card I*(m+d)) := by
  rw [Fintype.sum_sigma]
  have e := sum_le_card_nsmul (univ : Finset S.Plan) _ _ fun h _ => A.mass ok x h
  have b : Fintype.card S.Plan ≤ 2^(Fintype.card I*m) := by
    rw [Fintype.card_pi]
    have b := prod_le_prod' (s:=univ) (fun i _ => hist i)
    rw [prod_const,card_univ,← pow_mul,Nat.mul_comm m] at b
    exact b
  rw [card_univ,nsmul_eq_mul] at e
  rw [mul_add,pow_add]
  exact e.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast b) (by positivity))

theorem cover (ok : A.Buffered d) (hist : ∀ i, Fintype.card (S.Hist i) ≤ 2^m)
    (limit : (↑(Fintype.card I*(m+d):ℕ):ℝ) ≤ p.b*p.U) :
    A.admits := fun x =>
  (A.all ok hist x).trans (by simpa only [Real.rpow_natCast] using
    Real.rpow_le_rpow_of_exponent_le (x:=2) (by norm_num) limit)

end Stage.Action
end Digit

end AtgCheck.TagRoute
