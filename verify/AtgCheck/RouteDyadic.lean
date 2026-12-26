import AtgCheck.RouteBridge

/-! Exact arithmetic corresponding to circuit.scale. The exponent
of a dimension can itself have hundreds of digits. None of the tests
on exponents needs to expand the underlying matrices. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open Radix Event AtgCheck.Circuit
variable {K A V : Type}
open Bank
namespace Dyadic
variable {r t : ℕ} {T : Labels (Letters r t)} {S : Space J K} {H : ℝ}

structure Digits where
  u : ℕ
  h : ℕ
  w : ℕ
  deriving DecidableEq

namespace Digits
variable {x : Digits} {n j l : ℕ}

def Valid (x : Digits) (n j l : ℕ) : Prop :=
  x.u + (x.h+x.w) = n ∧
  ((x.h+x.w = 0) ∨ (x.h+x.w+l ≤ x.u ∧ l ≤ x.h)) ∧
  n ≤ 2*(x.u+x.h) ∧ 2*(x.u+x.h) ≤ n + (4*j + 3*l)

instance (x : Digits) (n j l : ℕ) : Decidable (x.Valid n j l) := by unfold Valid;infer_instance

def split (n j l : ℕ) : Digits :=
  if n ≤ 2*j+3*l then ⟨n,0,0⟩
  else let u := (n+l+1)/2; ⟨u,l,n-u-l⟩

theorem split_valid (n l : ℕ) (hj : 0 < j) : (split n j l).Valid n j l := by
  unfold split
  split
  · exact ⟨rfl,.inl rfl,by simp;omega,by simp;omega⟩
  simp only [Valid]
  exact ⟨by omega,.inr ⟨by omega,le_rfl⟩,by omega,by omega⟩

def radix (x : Digits) : Radix := ⟨2^x.u,2^x.h,2^x.w,by positivity,by positivity,by positivity⟩

theorem realized (ok : x.Valid n j l) :
    x.radix.order = 2^n ∧ Chosen (2^j) (2^l) x.radix := by
  obtain ⟨size,safe,small,large⟩ := ok
  have h : x.radix.order = 2^n := by
    rw [← size,pow_add,pow_add]
    rfl
  refine ⟨h,?_,?_,?_⟩
  · simp only [radix,v]
    rcases safe with a|⟨a,b⟩
    · left
      rw [show x.h=0 by omega,show x.w=0 by omega]
      simp
    right
    rw [← pow_add,← pow_add]
    exact ⟨Nat.pow_le_pow_right (by decide) (by omega),Nat.pow_le_pow_right (by decide) b⟩
  · rw [h]
    change 2^n ≤ (2^x.u * 2^x.h)^2
    rw [← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [h]
  change (2^x.u * 2^x.h)^2 ≤ 2^n * ((2^j)^4 * (2^l)^3)
  rw [← pow_add,← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Digits

lemma prime (j n : ℕ) (hi : 0 < j) : Radix.Smooth (2^j) (2^n) := by
  intro q pq divides
  have d := pq.dvd_of_dvd_pow divides
  exact (Nat.le_of_dvd (by decide) d).trans (Nat.le_self_pow hi.ne' _)

lemma bits_power (X : Type) [Fintype X] [Nonempty X] {d : ℕ} (x : bits X = d) :
    Fintype.card X = 2^d := by
  apply Nat.cast_injective (R:=ℝ)
  rw [← rpow_bits,x,Real.rpow_natCast,Nat.cast_pow,Nat.cast_ofNat]

end Dyadic
end AtgCheck.Route
