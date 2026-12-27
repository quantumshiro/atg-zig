import AtgCheck.TagRouteTick

/-! Affine schedules for the data, penalty and restoration phases. The source is an integer vector, including the vector of odd-width demands on a restoration step. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

structure Phase (I : Type) where
  initial : ℝ
  slope : ℝ
  source : I → ℕ
  factor : ℕ
  first : ℕ

namespace Phase
variable {q : I → Atom} {m w H g j L : ℕ} {σ : ℝ}
  {p y : Ledger I} {z u : I → ℝ} {R : Phase I}

def rate (R : Phase I) (w : ℕ) := (1/(R.factor:ℝ)) • Ledger.scaled w R.source

def send (R : Phase I) (m j : ℕ) :=
  fun i => Mesh.packet (R.factor*m) (R.first+j) (R.source i)

def time (R : Phase I) (m j : ℕ) := R.initial + (j:ℝ)/m*R.slope

structure Fits (R : Phase I) (m w H : ℕ) (σ : ℝ) : Prop where
  positive : 0 < R.factor
  start : R.first+m ≤ R.factor*m
  bits : ∀ i, R.source i ≤ w*H^2
  steep : |R.slope| ≤ 1
  range (j : ℕ) : j ≤ m → σ ≤ R.time m j ∧ R.time m j ≤ 1

lemma zero_time (R : Phase I) (m : ℕ) : R.time m 0 = R.initial := by simp [time]
lemma end_time (R : Phase I) (hm : 0 < m) : R.time m m = R.initial+R.slope := by
  simp [time,div_self (show (m:ℝ) ≠ 0 by positivity)]

lemma inc (R : Phase I) (m j : ℕ) :
    R.time m (j+1) - R.time m j = 1/(m:ℝ) * R.slope := by
  rw [time,time,Nat.cast_add,Nat.cast_one]
  ring

lemma close (R : Phase I) (hw : 0 < w) (m j : ℕ) (i : I) :
    |Ledger.scaled w (R.send m j) i - ((1/(m:ℝ)) • R.rate w) i| ≤ 1/(w:ℝ) := by
  have a := Mesh.near (R.factor*m) (R.first+j) (R.source i) hw
  simpa only [rate,send,Ledger.scaled,Pi.smul_apply,smul_eq_mul,Nat.cast_mul,one_div,
    mul_inv_rev, mul_assoc] using a

lemma Fits.rate (a : R.Fits m w H σ) (hw : 0 < w) (i : I) : |R.rate w i| ≤ (H:ℝ)^2 := by
  have h : 1 ≤ (R.factor:ℝ) := by exact_mod_cast a.positive
  have b : 0 ≤ Ledger.scaled w R.source i := Ledger.scaled_nn R.source w i
  rw [Phase.rate,Pi.smul_apply,smul_eq_mul,abs_of_nonneg (mul_nonneg (by positivity) b)]
  refine le_trans (mul_le_of_le_one_left b ?_) (Ledger.bounded (p:=⟨0,R.source⟩) a.bits hw i)
  exact (one_div_le_one_div_of_le zero_lt_one h).trans (by norm_num)

lemma Fits.send (a : R.Fits m w H σ) (hj : j < m) (i : I) : R.send m j i ≤ w*H^2 := by
  refine le_trans (Nat.sub_le _ _) (le_trans ?_ (a.bits i))
  have h : R.first+j+1 ≤ R.factor*m := le_trans (by omega) a.start
  have e : 0 < R.factor*m := by omega
  have d := (Mesh.envelope (R.factor*m) (R.first+j+1) (R.source i)).1
  have f : ((R.first+j+1:ℕ):ℝ) ≤ (R.factor*m:ℕ) := by exact_mod_cast h
  have g := (div_le_iff₀ (show 0 < ((R.factor*m:ℕ):ℝ) by positivity)).mpr
    (show ((R.first+j+1:ℕ):ℝ)*R.source i ≤ (R.source i:ℝ)*(R.factor*m:ℕ) from
      (mul_le_mul_of_nonneg_right f (Nat.cast_nonneg _)).trans_eq (mul_comm ..))
  exact_mod_cast d.trans g

end Phase

end AtgCheck.TagRoute
