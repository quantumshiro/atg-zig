import AtgCheck.TagRoutePicture

/-! A direct quantitative substitute for the compactness argument. Meeting all raised caps and missing at most two ticks of the demand total would force small discrepancy. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Motif
local instance : Laws := Laws.hwAssembled
variable {D E : Type} {B : Ball X D E} {x y : D → ℝ} {h q : ℕ}

namespace Picture
variable [Fintype D] {T : Picture D E} {p : Price ℚ X}

def toll (D : Type) [Fintype D] := 3*(Fintype.card D:ℝ)+3

def tight (T : Picture D E) (B : Ball X D E) (p : Price ℚ X) :=
  ∀ e, Ball.span p (pair B e) ≤ T.cap e

lemma le_toll : 3 ≤ toll D := by
  rw [toll]
  exact le_add_of_nonneg_left (by positivity)

lemma toll_pos : 0 < toll D := by unfold toll; positivity

omit [Fintype D] in
lemma reach (a : T.Fits h B x) (b : T.tight B p) (e : D ⊕ E) :
    Ball.span p (pair B e) - h*length B x e ≤ 3 := by
  have c := b e
  rw [cap,Nat.cast_add,Nat.cast_ofNat] at c
  linarith only [c,(a e).1]

lemma nearly (a : T.Fits h B x) (b : T.tight B p)
    (u : (T.mass:ℝ)-2 ≤ ∑ i, Ball.span p (B.pair i)) (i : D) :
    |Ball.span p (B.pair i) - h*x i| ≤ toll D := by
  refine abs_le.mpr ⟨?_,(reach a b (.inl i)).trans le_toll⟩
  have d := single_le_sum (f:=fun j => (T.target j:ℝ)+3-Ball.span p (B.pair j))
    (s:=univ) (fun j _ => sub_nonneg.mpr (show Ball.span p (B.pair j) ≤ (T.target j:ℝ)+3 from
      by simpa [cap,ticks,pair] using b (.inl j))) (mem_univ i)
  rw [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at d
  have v : h*x i < (T.target i:ℝ)+3 := by
    simpa [cap,ticks,length] using (a (.inl i)).2
  rw [mass,Nat.cast_sum] at u
  rw [toll]
  linarith only [u,v,d]

lemma small (hh : 0 < h) (a : T.Fits h B x) (b : T.tight B p)
    (u : (T.mass:ℝ)-2 ≤ ∑ i, Ball.span p (B.pair i)) :
    B.discrepancy x ≤ toll D/h := by
  have hp : 0 < (h:ℝ) := by positivity
  refine B.test_le (p:=p.scale (1/h) (by positivity))
    ⟨div_nonneg toll_pos.le hp.le,?_,?_⟩
  · intro i
    have e := abs_le.mp (nearly a b u i)
    rw [Ball.span,Price.d_scale,abs_le,one_div,inv_mul_eq_div]
    unfold Ball.span at e
    constructor <;> field_simp <;> linarith
  intro j
  have e : Ball.span p (B.link j)-h*B.length j ≤ toll D :=
    (reach a b (.inr j)).trans le_toll
  unfold Ball.span at *
  rw [Price.d_scale,one_div,inv_mul_eq_div]
  field_simp
  linarith

structure Failed (T : Picture D E) (B : Ball X D E) (h : ℕ) : Prop where
  pos : 0 < h
  failed : ∃ x, T.Fits h B x ∧ toll D/h < B.discrepancy x

theorem gap (f : T.Failed B h) (b : T.tight B p) :
    (∑ i, Ball.span p (B.pair i)) < (T.mass:ℝ)-2 := by
  obtain ⟨x,a,g⟩ := f.failed
  exact lt_of_not_ge fun u => g.not_ge (small f.pos a b u)

end Picture
end Motif

end AtgCheck.TagRoute
