import AtgCheck.PortSupply
import AtgCheck.ShrinkBound

/-! The loss at a refresh is paid by a fixed number of preceding
shrinks. The required final order can be selected after all the
intermediate degrees have been fixed. -/
noncomputable section
namespace AtgCheck.Poincare
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Finset
open scoped BigOperators Classical
local instance : Laws := Laws.hwAssembled

def restoreFactor (d c : ℕ) : ℝ := 2*2^d+16*2^c
def number (d c : ℕ) := 64*(d+c+7)
def grow (u : ℕ) := 9+2*2^u+2*u
def target (d c : ℕ) := grow^[number d c] (d+1)
def extra (v d c : ℕ) := target d c * (v-1)+1

theorem reduction (d c : ℕ) :
    Shrink.rho (63/32)^number d c * restoreFactor d c ≤ 1/4 := by
  have h : Shrink.rho (63/32)^64 ≤ 1/2 := by norm_num [Shrink.rho]
  have hc : 0≤Shrink.rho (63/32) := by norm_num [Shrink.rho]
  have hd : (2:ℝ)^d ≤ 2^(d+c) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hb : (2:ℝ)^c ≤ 2^(d+c) := pow_le_pow_right₀ (by norm_num) (by omega)
  have big : restoreFactor d c ≤ 2^(d+c+5) := by
    unfold restoreFactor
    rw [pow_add _ (d+c)]
    linarith [show 0 < (2:ℝ)^(d+c) by positivity]
  rw [number,pow_mul]
  refine le_trans (mul_le_mul (pow_le_pow_left₀ (pow_nonneg hc _) h _) big
    (by unfold restoreFactor;positivity) (by positivity)) ?_
  rw [one_div,inv_pow,← div_eq_inv_mul,pow_add _ (d+c),pow_add _ (d+c)]
  field_simp
  norm_num

theorem degree_step (u a : ℕ) :
    2^(grow u+a) = (256*2^a)*(2^(2*2^u+1)*2^u)*2^u := by
  unfold grow
  rw [show 9+2*2^u+2*u+a = 8+a+(2*2^u+1+u)+u by omega]
  simp only [pow_add]
  ring

theorem end_degree {v : ℕ} (hv : 0<v) (d c : ℕ) :
    grow (grow^[number d c - 1] (d+1)) + extra v d c = target d c*v+1 := by
  have n : 0<number d c := by unfold number;omega
  have eq : grow (grow^[number d c - 1] (d+1)) = target d c := by
    rw [← Function.iterate_succ_apply' grow, show (number d c - 1).succ = number d c by omega]
    rfl
  rw [extra,eq,← Nat.add_assoc,Nat.add_comm (target d c),← Nat.mul_succ,show (v-1).succ=v by omega]

variable {v d c : ℕ}

/-- Each choice includes the actual finite advice for all nonnegative
demand vectors, at the one selected order. -/
theorem select (hv : 0<v) (family : Family v d ((2:ℝ)^c)) :
    ∃ (X A : Type) (_ : Fintype X) (_ : Fintype A),
      Fintype.card X = 2^(target d c + extra v d c) ∧ Fintype.card A = 2^d ∧
      ∃ (w : Walk X A) (b : ℕ) (r s : ℚ),
        Loopless w ∧ Connected w ∧ 0 < b ∧ 0 < r ∧ r < s ∧
        (s:ℝ)^2 < 8*2^c ∧
        (Widths.net (mass (X:=X) (A:=A)) b r).Finite ∧
        ∀ x : Bool × X × X → ℝ, (∀ i, 0≤x i) →
        Widths.Implements endpoints (Widths.up b (Widths.normalized tie x)) (arc w)
          (Widths.net mass b r) := by
  obtain ⟨X,A,_,_,hx,ha,w,loop,conn,bd⟩ := family (target d c)
  let _ : Nonempty X := Fintype.card_pos_iff.mp (by rw [hx];positivity)
  let _ : Nonempty A := Fintype.card_pos_iff.mp (by rw [ha];positivity)
  obtain ⟨b,r,s,f⟩ := supply bd loop (by positivity)
  refine ⟨X,A,_,_,?_,ha,w,b,r,s,loop,conn,f⟩
  rw [hx,extra,← Nat.add_assoc,Nat.add_comm (target d c),← Nat.mul_succ,show (v-1).succ=v by omega]

end AtgCheck.Poincare
