import AtgCheck.S16CutLaw

/-! A uniform constant-loss corollary of the robust-cut estimate.
There is no flat existence hypothesis in the cut calculation. -/
noncomputable section
namespace AtgCheck.Transfer
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open scoped Classical
open Finset PerCopy
variable {S I J : Type} {t q b : ℕ} {E : ℝ}

namespace CutLaw
open AtgCheck.Cut Target

variable (B : Bundle S) (f : S → Bool)

def charge := Real.logb 2 (BundleCut.Target B f).rank

lemma power_rank (v : Entries B.Index t → ℂ) :
    (flatten ((copies B t).layout.map f) (reindex B t v)).rank =
      (flatten ((B.layout.pow t).map f) v).rank := by
  obtain ⟨φ,_⟩ := MenuPoint.exists_modular ℂ Bool
  have eq := congrArg (fun z => φ (Obj.map f z)) (format B v)
  change φ (Obj.map f (Raw.of _ _).obj) = φ (Obj.map f (Raw.of _ _).obj) at eq
  rw [flatten_rank,flatten_rank] at eq
  exact_mod_cast eq

lemma power_value (t : ℕ) :
    ((BundleCut.Target (copies B t) f).rank:ℝ) = (2:ℝ) ^ (t*charge B f) := by
  have eq : (copies B t).Y ℂ = reindex B t (power B t) :=
    funext (power_eq B)
  have pos : 0 < ((BundleCut.Target B f).rank:ℝ) := by
    rw [BundleCut.rank]
    exact_mod_cast prod_pos (fun _ _ => Fintype.card_pos)
  unfold BundleCut.Target
  rw [eq,power_rank,power,factor,prod_const,card_univ,Fintype.card_fin,
    mul_comm,Real.rpow_mul (by norm_num),charge,Real.rpow_logb (by norm_num) (by norm_num) pos,
    Real.rpow_natCast]

lemma half_log : Real.logb 2 (1+(1/2)/Real.sqrt (1-(1/2)^2)) ≤ 1 := by
  have h : 1/2 ≤ Real.sqrt (1-(1/2)^2) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have e : (1:ℝ)/2 / Real.sqrt (1-(1/2)^2) ≤ 1 :=
    (div_le_one (by linarith)).mpr h
  simpa using Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity) (show 1+(1/2)/Real.sqrt (1-(1/2)^2) ≤ 2 by linarith)

lemma fraction {R : ℝ} (pos : 0 ≤ R) (hq : 2 ≤ q) (hb : b ≤ q) :
    R / 8 ≤ (1-(1/2)^2)*R*(q-Real.logb 2 (1+(1/2)/Real.sqrt (1-(1/2)^2))) /
      (q+(b:ℝ)) := by
  have q' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have b' : (b:ℝ) ≤ q := by exact_mod_cast hb
  rw [le_div_iff₀ (by positivity)]
  rw [show R / 8 * (q+(b:ℝ)) = R * ((q+(b:ℝ))/8) by ring,mul_comm _ R, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [half_log]) pos

theorem lower (hq : 2 ≤ q) (hb : b ≤ q) (he : E ≤ 1/4) :
    Lower (bound (B.layout.pow t) f) (power B t) q b E (t*charge B f - 3) := by
  intro z l g u eq hz hg hl cost
  have sq : square (reindex B t l) ≤ (1/2:ℝ)^2 * square ((copies B t).Y ℂ) := by
    rw [Target.norm]
    exact (hl.trans he).trans (by linarith [norm_ge B t])
  have split := Target.add B eq
  rw [add_right_comm] at split
  have le := (le_max_right _ _).trans (BundleCut.robust (copies B t) f
    (reindex B t z) (reindex B t g) (reindex B t l) split q b (by omega)
    (fun _ => hz _) (fun _ => hg _) (1/2) (by norm_num) (by norm_num) sq)
  rw [←Nat.cast_prod,←BundleCut.rank,power_rank] at le
  have lower := (fraction (Nat.cast_nonneg _) hq hb).trans (le.trans cost)
  rw [power_value] at lower
  have want : (2:ℝ)^(t*charge B f - 3) ≤ 2^u := by
    rw [Real.rpow_sub (by norm_num)]
    norm_num
    exact lower
  exact (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)).mp want

end CutLaw
end AtgCheck.Transfer
