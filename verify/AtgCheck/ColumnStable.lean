import AtgCheck.ColumnCircuit
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Lemma 10.3 with constants on padded and unpadded lengths. Records
are indexed by their stable key. The returned permutation moves
arbitrary payloads without any data-dependent wiring between calls. -/
noncomputable section
namespace AtgCheck.Column
open scoped Classical
open Finset

variable {R : Type} [LinearOrder R] {n r s : ℕ}

open OAI.NumberTheory.HeckeWeil.Flats
variable {b h : ℕ} {w : Work}

abbrev Key (R : Type) (n : ℕ) := WithTop (R ×ₗ Fin n)
def pad (x : Fin n → R) (i : Fin r) : Key R n :=
  if h : i.val < n then ↑(toLex (x ⟨i.val,h⟩, (⟨i.val,h⟩ : Fin n))) else ⊤

lemma stable (le : n ≤ r) (x : Fin n → R) {y : Fin r → Key R n}
    (h : Sorts (pad x) y) (i : Fin n) :
    y (Fin.castLE le i) = ↑(toLex (x (Tuple.sort x i),Tuple.sort x i)) := by
  obtain ⟨⟨σ,hσ⟩,mono⟩ := h
  have row : y = pad x ∘ σ := funext hσ
  rw [row] at mono ⊢
  obtain ⟨τ,real⟩ := Bitonic.seq_sorted le (pad x) σ id mono (by
    intro j k hj hk
    simp only [id,pad,dif_pos hj,dif_neg (not_lt.mpr hk),WithTop.coe_lt_top])
  have output (k : Fin n) :
      (pad x ∘ σ) (Fin.castLE le k) = ↑(toLex (x (τ k), τ k)) := by
    simp [real,pad]
  have ordered (k l : Fin n) (hkl : k ≤ l) :
      x (τ k) < x (τ l) ∨ x (τ k) = x (τ l) ∧ τ k ≤ τ l := by
    have h := mono (show Fin.castLE le k ≤ Fin.castLE le l from hkl)
    rw [output,output,WithTop.coe_le_coe,Prod.Lex.toLex_le_toLex] at h
    exact h
  have eq : τ = Tuple.sort x := Tuple.eq_sort_iff.mpr
    ⟨fun k l hkl => (ordered k l hkl).elim le_of_lt (fun e => e.1.le),
     fun k l hkl e => ((ordered k l hkl.le).resolve_left (not_lt.mpr e.ge)).2.lt_of_ne
       (τ.injective.ne hkl.ne)⟩
  rw [output,eq]

lemma pad_size (hb : 4 ≤ b) (le : 2^b ≤ n) :
    b ≤ Nat.clog 2 n ∧ 2^Nat.clog 2 n < 2*n := by
  have e := Nat.le_pow_clog (by decide : 1<2) n
  have h := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (le.trans e)
  have len : 1 < n := (by decide : 1<(2:ℕ)^4).trans_le ((Nat.pow_le_pow_right (by decide) hb).trans le)
  have d := Nat.pow_pred_clog_lt_self (by decide : 1<2) len
  have p : (Nat.clog 2 n).pred + 1 = Nat.clog 2 n := Nat.succ_pred_eq_of_pos (by omega)
  have m := Nat.mul_lt_mul_of_pos_left d (by decide : 0<2)
  rw [← pow_succ',p] at m
  exact ⟨h,m⟩

lemma Plan.fixed (p : Plan b (Nat.clog 2 n) w) (hb : 4 ≤ b) (le : 2^b ≤ n)
    {c : ℕ} (bound : n ≤ (2^b)^c) :
    w.layers ≤ 4*c^8 ∧ w.calls*2^b ≤ 8*n*c^8 := by
  rw [← pow_mul] at bound
  have t := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr bound
  have low := p.polynomial.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left t 8))
  rw [mul_pow,mul_comm (b^8),← mul_assoc] at low
  have l := Nat.le_of_mul_le_mul_right low (by positivity)
  refine ⟨l,p.work.1.trans ?_⟩
  apply (Nat.mul_le_mul (pad_size hb le).2.le l).trans
  exact le_of_eq (by ring)

lemma Plan.bound (p : Plan b (Nat.clog 2 n) w) (hb : 4 ≤ b) (le : 2^b ≤ n) :
    (w.calls:ℝ)*2^b + w.permuted ≤
    16 * n * (1 + Real.logb 2 n / Real.logb 2 (2^b))^8 := by
  obtain ⟨_,d⟩ := pad_size hb le
  have pn : 0 < (n:ℝ) := by exact_mod_cast (show 0<n from lt_of_lt_of_le (by positivity) le)
  have pb : 0 < (b:ℝ) := by exact_mod_cast (show 0<b by omega)
  have upper : (Nat.clog 2 n:ℝ) ≤ 1+Real.logb 2 n := by
    rw [← Real.logb_self_eq_one (b:=2) (by norm_num),← Real.logb_mul (by norm_num) pn.ne',
        Real.le_logb_iff_rpow_le (by norm_num) (by positivity),Real.rpow_natCast]
    exact_mod_cast d.le
  have height : (Nat.clog 2 n:ℝ) ≤ (1+Real.logb 2 n / b)*b := by
    have : (1:ℝ) ≤ b := by exact_mod_cast (show 1≤b by omega)
    rw [add_mul,div_mul_cancel₀ _ pb.ne',one_mul]
    linarith only [upper,this]
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]
  apply le_of_mul_le_mul_right _ (pow_pos pb 8)
  have pos : ((w.calls:ℝ)*2^b + w.permuted)*(b:ℝ)^8 ≤
      8 * 2^(Nat.clog 2 n) * (Nat.clog 2 n:ℝ)^8 := by exact_mod_cast p.positions
  apply pos.trans
  have v : (2:ℝ)^(Nat.clog 2 n) ≤ 2*n := by exact_mod_cast d.le
  refine (mul_le_mul (mul_le_mul_of_nonneg_left v (by norm_num))
    (pow_le_pow_left₀ (by positivity) height 8) (by positivity) (by positivity)).trans_eq ?_
  ring

/-- All lengths, any stable device, and a single data-independent plan. -/
theorem lifting (hb : 4 ≤ b) (le : 2^b ≤ n) :
    ∃ w, Plan b (Nat.clog 2 n) w ∧
    ((w.calls:ℝ)*2^b + w.permuted ≤ 16*n*(1+Real.logb 2 n/Real.logb 2 (2^b))^8) ∧
    (∀ c : ℕ, n ≤ (2^b)^c → w.layers ≤ 4*c^8 ∧ w.calls*2^b ≤ 8*n*c^8) ∧
    ∀ (R : Type) [LinearOrder R] (d : Device (Key R n) b), (∀ x, Sorts x (d x)) →
    ∀ x : Fin n → R, ∃ y : Fin (2^Nat.clog 2 n) → Key R n, Circuit d w (pad x) y ∧
      ∀ i : Fin n, y (Fin.castLE (Nat.le_pow_clog (by decide : 1<2) n) i) =
        ↑(toLex (x (Tuple.sort x i),Tuple.sort x i)) := by
  obtain ⟨w,p⟩ := make hb (pad_size hb le).1
  refine ⟨w,p,p.bound hb le,fun _ => p.fixed hb le,?_⟩
  intro R _ d ok x
  obtain ⟨y,h⟩ := Sorts.exists_out (pad (r:=2^Nat.clog 2 n) x)
  exact ⟨y,p.realize d ok rfl _ _ h,stable _ x h⟩

end AtgCheck.Column
