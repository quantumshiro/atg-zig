import AtgCheck.RouteMotion
import AtgCheck.RoutePlainSlice

/-! The baseline w+1 certificate of §17.1 for arbitrary dense steps,
with no rank assumption, no structural tying, and no separation
requirement beyond weak time order on the line. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open Radix Event AtgCheck.Circuit
variable {K A V : Type}
open AtgCheck.Laurent TensorRate.Copy
variable {M : Type} {T : Labels I} {H : ℝ}

namespace Labels
variable [Fintype I] (T : Labels I)

def ideal (η : ℝ) := TensorRate.Copy.P (tensorObj (T.bundle η).layout ((T.bundle η).Y ℂ))

lemma lower_ideal (η : ℝ) : bits T.Endpoint ≤ T.ideal η := by
  rw [T.weight,ideal,T.price]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro i _
  have e : 1 ≤ label η (T.pos i) := by
    unfold label
    linarith only [dist_triangle origin (line η (T.pos i)) goal,chord]
  exact le_mul_of_one_le_right (bits_nonneg _) e

end Labels

lemma plain_budget (hs : 3 ≤ s) (hn : 1 ≤ n) (bound : n-(s^60)⁻¹ ≤ x) :
    (1+height s n^2)*n ≤ x+1 := by
  have pos : 0 < s := by linarith
  have np : 0 < n := by linarith
  have h : (s^60)⁻¹ ≤ (s^50)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ (by linarith) (by decide))
  have l : (s^50)⁻¹ ≤ 1/2 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have le : s ≤ s^50 := by
      simpa using pow_le_pow_right₀ (show 1 ≤ s by linarith) (by decide : 1 ≤ (50:ℕ))
    linarith
  rw [height_sq pos np,add_mul,one_mul,mul_inv_rev]
  have e : n⁻¹*(s^50)⁻¹*n = (s^50)⁻¹ := by field_simp
  linarith

namespace Plain
variable [Fintype M] [DecidableEq M] [Nonempty M] [Fintype I] (D : Plain M T)

theorem certificate (l : List I) (hs : 3 ≤ s) (hn : 1 ≤ bits M)
    (size : bits M-(s^60)⁻¹ ≤ bits T.Endpoint)
    (ordered : l.Pairwise fun i j => T.pos j ≤ T.pos i)
    (range : ∀ i ∈ l, 1/3 ≤ T.pos i ∧ T.pos i ≤ 1) (norm : D.Bounds H) :
    ∃ z : AtgCheck.Transfer.Certificate
      (Bound (T.bundle (height s (bits M))).layout) (D.tensor l)
      (T.ideal (height s (bits M))+1) (Variables M T),
      z.Fits (l.length+2) (Fintype.card M^(l.length+1)) H := by
  let η := height s (bits M)
  have cost := (plain_budget hs hn size).trans
    (add_le_add (T.lower_ideal η) le_rfl)
  have valid (w : Variables M T → ℂ) : Bound (T.bundle η).layout
      (fun x => MvPolynomial.eval₂ (Int.castRingHom ℂ) w ((D.product l).polynomials x))
      (T.ideal η+1) := by
    erw [← funext ((D.product l).specialize w)]
    exact fun p hp ne => (D.price w (η:=η) l ordered range p hp ne).trans cost
  have value := D.restored l
  rw [← value]
  exact ⟨⟨(D.product l).polynomials,D.assignment,(D.product l).specialize D.assignment,valid⟩,
    fun x => (D.budget l x).degree,fun x => (D.budget l x).mass,D.norm norm⟩

end Plain
end AtgCheck.Route
