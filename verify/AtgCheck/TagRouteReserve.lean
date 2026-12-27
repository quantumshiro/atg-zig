import AtgCheck.TagRouteProgram

/-! The withheld half of the demands. Cumulative rounding sends the smaller half at the start, never increasing the ideal starting score. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Restore
variable [Fintype I] {q : I → Atom} {m w H g j L : ℕ} {σ f : ℝ}
  {p y : Ledger I} {x z u : I → ℝ}

def route (p : Ledger I) (s : ℝ) (m : ℕ) : Phase I :=
  ⟨s/2,s/2,p.pending,2,m⟩

def hold (p : Ledger I) (f : ℝ) (m : ℕ) : Ledger I :=
  ⟨p.paid+f,fun i => Mesh.prefixBits (2*m) m (p.pending i)⟩

omit [Fintype I] in
lemma complete (hm : 0 < m) (i : I) :
    (hold p f m).pending i + ∑ j ∈ range m, (route p s m).send m j i = p.pending i :=
  Mesh.restore _ hm

omit [Fintype I] in
lemma capped (hp : p.capped w H) (hm : 0 < m) :
    (hold p f m).capped w H := by
  intro i
  have d := congrArg (fun a : ℕ => a) (complete (p:=p) (f:=f) (s:=1) hm i)
  change (hold p f m).pending i + _ = p.pending i at d
  exact le_trans (Nat.le_add_right _ _) (d.le.trans (hp i))

omit [Fintype I] in
lemma half (p : Ledger I) (hm : 0 < m) :
    (hold p f m).load w ≤ ((1:ℝ)/2) • p.load w := by
  intro i
  have h := div_le_div_of_nonneg_right (Mesh.held (p.pending i) hm) (Nat.cast_nonneg w)
  refine h.trans_eq ?_
  rw [Pi.smul_apply,smul_eq_mul,Ledger.load,Ledger.scaled]
  ring

lemma monotone (hs : 0 < s) (hz : 0 ≤ z) (h : z ≤ u) :
    Box.dual q n s z ≤ Box.dual q n s u := by
  have d := Box.lower q (n:=n) (s:=s) (z:=z) (u:=u) hs
  rw [Box.drift,sub_self,zero_mul,sub_zero] at d
  have a : 0 ≤ innerN n (u-z) (Box.arg q s z) := div_nonneg
    (sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (h i))
      (Box.feasible q hs hz i).1) (by positivity)
  exact (le_add_of_nonneg_right a).trans d

lemma start (p : Ledger I) (hm : 0 < m) (hs : 0 < s) :
    (hold p f m).score q n w (s/2) ≤ p.paid+f+Box.dual q n s (p.load w)/2 := by
  have d := monotone (q:=q) (n:=n) (half_pos hs) ((hold p f m).nn w) (half p hm)
  rw [show s/2=(1:ℝ)/2*s by ring,Box.scaled q hs (by norm_num)] at d
  rw [Ledger.score,show s/2=(1:ℝ)/2*s by ring]
  exact add_le_add le_rfl (d.trans_eq (by ring))

omit [Fintype I] in
lemma fits (hp : p.capped w H) (hσ : 0 < σ) (hs : σ ≤ s/2)
    (unit : s ≤ 1) (hm : 0 < m) :
    (route p s m).Fits m w H σ := by
  have a := lt_of_lt_of_le hσ hs
  refine ⟨by simp [route], by simp [route,two_mul],hp,?_,?_⟩
  · change |s/2| ≤ 1
    rw [abs_of_pos a]
    linarith
  intro j hj
  have l : 0 ≤ (j:ℝ)/m := by positivity
  have u : (j:ℝ)/m ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hj)
  change σ ≤ s/2+(j:ℝ)/m*(s/2) ∧ s/2+(j:ℝ)/m*(s/2) ≤ 1
  exact ⟨hs.trans (le_add_of_nonneg_right (mul_nonneg l a.le)),by
    linarith [mul_le_of_le_one_left a.le u]⟩

end Restore

end AtgCheck.TagRoute
