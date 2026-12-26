import OAI.NumberTheory.HeckeWeil.Flats.Euc.MeshProof
import OAI.NumberTheory.HeckeWeil.T.Exact.Laws
import Mathlib.Data.Nat.Log

/-! Quantitative version of the OpenAI port construction. -/
noncomputable section
namespace AtgCheck.Mesh
open OAI.NumberTheory.HeckeWeil.Flats Euc Euc.Box
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Finset
open scoped BigOperators Classical
local instance : Laws := Laws.hwAssembled

variable {k g j n b : ℕ}

/-- Squared corner error, normalized to unit axis length. -/
def Gap (k g : ℕ) : Prop :=
  ∀ p : Price ℚ (Finset (Fin k)),
    ¬ ∀ s t, |hop p s t - (symmDiff s t).card| ≤ 1/(2:ℝ)^g

def period (k g : ℕ) := 2*k*2^g
def exponent (k g : ℕ) := g+1+2*k
def factor (k g : ℕ) : ℝ := 1 - 1/(period k g:ℝ)
def tolerance (k g : ℕ) : ℝ := 1/(2:ℝ)^(exponent k g)

lemma period_ge (k2 : 2 ≤ k) : 2 ≤ period k g :=
  le_trans (by omega : 2 ≤ 2*k) (Nat.le_mul_of_pos_right _ (by positivity))

lemma factor_ge (k2 : 2 ≤ k) : 1/2 ≤ factor k g := by
  have h : (2:ℝ) ≤ period k g := by exact_mod_cast period_ge k2
  have := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) h
  unfold factor
  linarith

lemma tolerance_pos : 0 < tolerance k g := by unfold tolerance; positivity

/-- A gap gives explicit contraction and scatter tolerances. The two
halves of the gap pay separately for scatter and near-saturation. -/
theorem discount (k2 : 2 ≤ k) (gap : Gap k g) : Gain k (factor k g) (tolerance k g) := by
  have kp : 0 < k := by omega
  let N := Fintype.card (Finset (Fin k) × Finset (Fin k))
  have number : (N:ℝ) = 2^(2*k) := by
    simp [N,Fintype.card_finset,two_mul,pow_add]
  have charge : N * tolerance k g = 1/2^g/2 := by
    rw [number,tolerance,exponent,pow_add,pow_succ]
    field_simp
  intro G _ _ p bit w pos conc a edge
  by_contra! h
  have fee : factor k g * (k * w) = k * w - (1/2^g/2)*w := by
    simp only [factor,period,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
  rw [fee] at h
  obtain ⟨q,sampled⟩ := sample_cube p bit conc a
  apply gap (q.scale (Real.sqrt w)⁻¹ (by positivity))
  intro s t
  apply le_of_mul_le_mul_right _ pos
  rw [hop,Price.d_scale,mul_pow,inv_pow,Real.sq_sqrt pos.le,
    show ∀ x, |x| * w = |x * w| by simp [abs_mul, abs_of_pos pos],sub_mul,mul_right_comm,inv_mul_cancel₀ pos.ne',one_mul]
  refine (abs_sub_le _ (shift (hop p) (∑ i ∈ symmDiff s t, a i)) _).trans ?_
  refine (add_le_add (sampled s t)
    (near_max p bit a (δ := (1/2^g/2)*w) (by positivity) edge h.le _)).trans ?_
  change (N:ℝ) * _ + _ ≤ _
  rw [← mul_assoc,charge]
  exact le_of_eq (by ring)


/-! ### Finite depth and concentration -/


lemma calm_at {A ε : ℝ} (ap : 0 < A) (ep : 0 < ε) (np : 0 < n)
    (cap : (32 * A ^ 4 / ε)^2 / (ε^2/2) ≤ (n:ℝ))
    (p : Price ℚ (Word n b)) (h : Smooth A p) : Concentrated p ε := by
  intro a
  apply concentration ep _ _ (modulus ap h np ep a)
  · positivity
  · rw [div_le_iff₀ (by positivity)] at cap
    rw [div_pow,sq (n:ℝ),← div_div,mul_div_cancel₀ _ (by positivity)]
    exact (div_le_iff₀' (by positivity)).mpr cap

/-- A single concentration estimate works at every height. Since
k * factor ≥ 1, the smallest admissible scale is the leaf budget. -/
theorem iterate (p : Price ℚ (Word n b)) (k2 : 2 ≤ k) (gap : Gap k g)
    (m : ℕ) (base : ℝ) (bp : 0 < base)
    (cost : ∀ x, wt x ≤ m → shift (hop p) x ≤ base)
    (calm : Concentrated p (tolerance k g * base))
    (i : ℕ) (x : Word n b) (size : wt x ≤ k^i * m) :
    shift (hop p) x ≤ (factor k g * k)^i * base := by
  have kg : (2:ℝ) ≤ k := by exact_mod_cast k2
  have large : 1 ≤ factor k g * k := by
    have h := mul_le_mul (factor_ge (g := g) k2) kg (by norm_num) (by linarith [factor_ge (g := g) k2])
    linarith
  induction i generalizing x with
  | zero =>
    simpa using cost x (by simpa using size)
  | succ i ih =>
    rw [pow_succ',mul_assoc] at size
    obtain ⟨a,weight,rfl⟩ := partition x _ _ size
    let w := (factor k g*k)^i*base
    have le : base ≤ w := le_mul_of_one_le_left bp.le (one_le_pow₀ large)
    have h : Concentrated p (tolerance k g*w) := fun u =>
      (calm u).trans (mul_le_mul_of_nonneg_left le tolerance_pos.le)
    exact (discount k2 gap p bit w (bp.trans_le le) h a
      fun l => ih _ (weight l)).trans_eq (by unfold w; rw [pow_succ']; ring)

/-- All increments have mean square at most one for the smoothed price.
This is a finite sufficient test, with no eventuality quantifiers. -/
theorem smooth (k2 : 2 ≤ k) (gap : Gap k g)
    (m : ℕ) (mp : 0 < m) (count : n = k^j*m)
    {A : ℝ} (ap : 1 ≤ A)
    (depth : (factor k g)^j*A^2 ≤ 1)
    (cap : (32 * A^4 / (tolerance k g / (k:ℝ)^j))^2 /
        ((tolerance k g / (k:ℝ)^j)^2/2) ≤ (n:ℝ))
    (p : Price ℚ (Word n b)) (h : Smooth A p) (a : Word n b) :
    shift (hop p) a ≤ 1 := by
  have kp : 0 < k := by omega
  have np : 0 < n := count.symm ▸ Nat.mul_pos (pow_pos kp _) mp
  have a0 : 0 < A := zero_lt_one.trans_le ap
  have tp := tolerance_pos (k:=k) (g:=g)
  let base := A^2/(k:ℝ)^j
  have bp : 0 < base := by unfold base; positivity
  have cost (x : Word n b) (le : wt x ≤ m) : shift (hop p) x ≤ base := by
    apply expect_le univ_nonempty
    intro y _
    refine (h y _).trans ?_
    rw [H_step]
    refine (mul_le_mul_of_nonneg_left (show (wt x:ℝ) ≤ m by exact_mod_cast le)
      (show 0 ≤ A^2/(n:ℝ) by positivity)).trans_eq ?_
    rw [count,Nat.cast_mul,Nat.cast_pow]
    unfold base
    field_simp
  have sc : Concentrated p (tolerance k g * base) := by
    intro x
    refine (calm_at a0 (by positivity) np cap p h x).trans ?_
    rw [div_eq_mul_one_div (tolerance k g)]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (one_le_pow₀ ap) (by positivity)) tp.le
  refine (iterate p k2 gap m base bp cost sc j a ((max_wt _).trans count.le)).trans ?_
  rw [mul_pow]
  unfold base
  exact le_trans (le_of_eq (by field_simp)) depth


/-! ### Explicit sizes -/

def depth (k g b : ℕ) := period k g * (4*Nat.clog 2 b)

def pad (k g b : ℕ) :=
  11 + 16*Nat.clog 2 b + 4*(exponent k g + depth k g b*Nat.clog 2 k)

def weight (k g b : ℕ) := k^(depth k g b) * 2^(pad k g b)

lemma scale (n : ℕ) : (n:ℝ) ≤ (2:ℝ)^(Nat.clog 2 n) := by
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n

lemma half (k2 : 2 ≤ k) : (factor k g)^(period k g) ≤ 1/2 := by
  let q := period k g
  have qp : 0 < q := lt_of_lt_of_le (by decide : 0 < 2) (period_ge k2)
  have small : 0 ≤ factor k g := (by norm_num : (0:ℝ) ≤ 1/2).trans (factor_ge k2)
  have two : 2 ≤ (1 + 1/(q:ℝ))^q := by
    have h := one_add_mul_le_pow (a := 1/(q:ℝ)) (by linarith [show (0:ℝ) < 1/q by positivity]) q
    exact le_trans (le_of_eq (by field_simp; ring)) h
  have one : factor k g * (1+1/(q:ℝ)) ≤ 1 := by
    change (1-1/(q:ℝ))*(1+1/(q:ℝ)) ≤ 1
    linear_combination sq_nonneg (1/(q:ℝ))
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_left two (pow_nonneg small q)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (by positivity) one

lemma enough (k2 : 2 ≤ k) :
    (factor k g)^(depth k g b)*((b:ℝ)^2)^2 ≤ 1 := by
  have h' := pow_le_pow_left₀ (pow_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans
    (factor_ge (g:=g) k2)) _) (half (g:=g) k2) (4*Nat.clog 2 b)
  rw [depth,pow_mul]
  apply (mul_le_mul h' (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) (scale b) 2) 2) (by positivity) (by positivity)).trans
  rw [one_div,inv_pow,← pow_mul,← pow_mul,show Nat.clog 2 b*(2*2) = 4*Nat.clog 2 b by omega]
  exact (inv_mul_cancel₀ (by positivity)).le

lemma capacity (k2 : 2 ≤ k) (bp : 0 < b) :
    let j := depth k g b
    let e := tolerance k g/(k:ℝ)^j
    (32*((b:ℝ)^2)^4/e)^2 / (e^2/2) ≤ ((b*weight k g b : ℕ):ℝ) := by
  intro i e
  have kp : 0 < k := by omega
  have id : (32*((b:ℝ)^2)^4/e)^2 / (e^2/2) =
      2^11 * (b:ℝ)^16 * ((2:ℝ)^(exponent k g)*k^i)^4 := by
    unfold e tolerance
    field_simp
    ring
  rw [id]
  have lo : (2:ℝ)^(pad k g b) ≤ ((b*weight k g b:ℕ):ℝ) := by
    exact_mod_cast ((Nat.le_mul_of_pos_left _
      (pow_pos kp (depth k g b))).trans (Nat.le_mul_of_pos_left _ bp))
  refine le_trans ?_ lo
  unfold pad
  rw [pow_add,pow_add,Nat.mul_comm 16,pow_mul,Nat.mul_comm 4,pow_mul,
    pow_add,Nat.mul_comm (depth k g b),pow_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (scale b) 16) (by positivity))
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (scale k) i) (by positivity)) 4)
    (by positivity) (by positivity)


/-! ### Translation bounds and mesh construction -/

variable {r : ℕ}

/-- Uniform bound for each translation, assuming the cap on all
weight-m generators. The comparison holds for every price on the word
space. No choice of graph based on the price is required. -/
theorem translated (k2 : 2 ≤ k) (gap : Gap k g) (bp : 0 < b)
    (eq : n = b * weight k g b)
    (p : Price ℚ (Word n b))
    (bound : ∀ x (a : Ports n b (weight k g b)), p.d x (x + a.val) ≤ 1)
    (a : Word n b) : shift (hop p) a ≤ 9 := by
  let i := depth k g b
  let m := b * 2^(pad k g b)
  have mp : 0 < m := by unfold m; positivity
  have count : n = k^i * m := by rw [eq]; unfold weight i m; ring
  have ap : 1 ≤ (b:ℝ)^2 := one_le_pow₀ (by exact_mod_cast bp)
  obtain ⟨q,hq,near⟩ := polish p (prepay p b _ bp eq.le bound)
  have step : shift (hop q) a ≤ 1 :=
    smooth k2 gap m mp count ap (enough k2)
      (by rw [eq]; exact capacity k2 bp) q hq a
  have loss (x : Word n b) : hop p x (x+a) ≤ 3 * hop q x (x+a) + 6 := by
    unfold hop
    refine (pow_le_pow_left₀ (d_nn ..) (near ..) 2).trans ?_
    linear_combination 2 * sq_nonneg (q.d x (x+a)-1)
  refine (expect_le_expect (s := univ) fun x _ => loss x).trans ?_
  rw [expect_add_distrib,Fintype.expect_const,← mul_expect]
  unfold shift at step
  linarith

theorem center (k2 : 2 ≤ k) (gap : Gap k g) (bp : 0 < b)
    (eq : n = b * weight k g b)
    (p : Price ℚ (Word n b))
    (bound : ∀ x (a : Ports n b (weight k g b)), p.d x (x + a.val) ≤ 1) :
    ∃ x, (𝔼 y, p.d x y) ≤ 3 := by
  have h : (𝔼 x, 𝔼 y, hop p x y) ≤ 9 := by
    rw [pairs]
    exact expect_le univ_nonempty fun a _ => translated k2 gap bp eq p bound a
  obtain ⟨x,_,small⟩ := exists_le_of_expect_le univ_nonempty h
  refine ⟨x,?_⟩
  have e := expect_le_expect (s:=univ) fun y _ =>
    show 6*p.d x y ≤ hop p x y + 9 from by
      unfold hop
      linear_combination sq_nonneg (p.d x y-3)
  rw [← mul_expect,expect_add_distrib,Fintype.expect_const] at e
  linarith

/-- Count directions before removing the zero translation or padding.
The padded loopless graph also fits the power-of-two degree bound. -/
lemma directions (m : ℕ) (eq : n = b*m) (e : b = 2*r) :
    ((2^(n+b*m))^r : ℕ) = 2^(b*n) ∧
    Fintype.card (Ports n b m) ≤ 2^(n+b*m) := by
  refine ⟨?_,degree m⟩
  rw [← pow_mul,eq,e]
  congr 1
  ring

/-- The concrete schedule instantiates the same reversible mesh interface
used by OpenAI. Its size is explicit in the squared gap, k and r. -/
theorem construct (k2 : 2 ≤ k) (gap : Gap k g) (rp : 0 < r) (e : b = 2*r)
    (eq : n = b * weight k g b) :
    let d := Fintype.card (Ports n b (weight k g b))
    d^r ≤ 2^(b*n) ∧ Nonempty (Euc.Mesh (2^(b*n)) d) := by
  obtain ⟨num,amt⟩ := directions _ eq e
  have bp : 0 < b := by omega
  exact ⟨(Nat.pow_le_pow_left amt r).trans_eq num,
    transport (r:=b) eq.le (center k2 gap bp eq)⟩

/-- Exact logical connection to the gap used in Proposition 5.7.
The quantitative direction above takes the gap as data. -/
theorem missing_iff : ¬ Euc.Flat k ↔ ∃ g, Gap k g := by
  constructor
  · intro fail
    obtain ⟨ε,ep,h⟩ := exclusion fail
    obtain ⟨l,hℓ⟩ := pow_unbounded_of_one_lt (1/ε) (by norm_num : (1:ℝ) < 2)
    have le : 1/(2:ℝ)^l ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ ep] at hℓ
      linarith
    exact ⟨l,fun p u => h p (fun s t => (u s t).trans le)⟩
  · rintro ⟨l,gap⟩ ⟨p,d⟩
    apply gap (p.pull corner)
    intro s t
    rw [hop,Price.d_pull,d,corner_sq,sub_self,abs_zero]
    positivity

end AtgCheck.Mesh
