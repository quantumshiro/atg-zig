import AtgCheck.RouteExceptions

/-! The factor selection in (17.7). Starting with a bound on prime
divisors, construct the two digits and the high bin exactly. The one
uniform discrepancy estimate also covers the small-order fallback. -/
noncomputable section
namespace AtgCheck.Route.Radix
open scoped Classical
open Finset
variable {P d L k t : ℕ} {D : Radix}

def Smooth (P d : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ d → p ≤ P

lemma Smooth.of_dvd (sm : Smooth P d) (h : t ∣ d) : Smooth P t :=
  fun _ prime divides => sm _ prime (dvd_trans divides h)

lemma cross (f : List ℕ) (a : ℕ) (ha : 0 < a)
    (all : ∀ p ∈ f, 0 < p ∧ p ≤ P)
    (lo : t ≤ (a*f.prod)^k) (hi : a^k ≤ t*P^k) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u*v = a*f.prod ∧ t ≤ u^k ∧ u^k ≤ t*P^k := by
  induction f generalizing a with
  | nil => exact ⟨a,1,ha,by decide,rfl,by simpa using lo,hi⟩
  | cons p rest ih =>
    by_cases good : t ≤ a^k
    · exact ⟨a,_,ha,List.prod_pos fun q h => (all q h).1,rfl,good,hi⟩
    obtain ⟨hp,small⟩ := all p List.mem_cons_self
    rw [List.prod_cons,← Nat.mul_assoc] at lo ⊢
    exact ih (a*p) (Nat.mul_pos ha hp)
      (fun q h => all q (List.mem_cons_of_mem _ h)) lo
      (by rw [mul_pow];exact Nat.mul_le_mul (Nat.le_of_not_ge good) (Nat.pow_le_pow_left small _))

theorem take_factors (hp : 0 < P) (hd : 0 < d) (sm : Smooth P d)
    (ht : 0 < t) (lo : t ≤ d^k) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u*v = d ∧ t ≤ u^k ∧ u^k ≤ t*P^k := by
  have all (p : ℕ) (h : p ∈ d.primeFactorsList) : 0 < p ∧ p ≤ P := by
    obtain ⟨prime,divides⟩ := (Nat.mem_primeFactorsList hd.ne').mp h
    exact ⟨prime.pos,sm p prime divides⟩
  have start : 1^k ≤ t*P^k := by
    rw [one_pow]
    exact Nat.succ_le_of_lt (by positivity)
  simpa only [one_mul,Nat.prod_primeFactorsList hd.ne'] using
    cross d.primeFactorsList 1 (by decide) all (t:=t) (k:=k)
      (by simpa only [one_mul,Nat.prod_primeFactorsList hd.ne'] using lo) start

/-- The middle inequality also bounds the bit excess when L=1. -/
structure Chosen (P L : ℕ) (D : Radix) : Prop where
  safe : (D.v = 1 ∧ D.w = 1) ∨ (L * D.v ≤ D.u ∧ L ≤ D.h)
  lower : D.order ≤ (D.u*D.h)^2
  upper : (D.u*D.h)^2 ≤ D.order * (P^4*L^3)

lemma unsplit (hp : 0 < P) (hd : 0 < d) (small : d ≤ P^2*L^3) :
    ∃ D : Radix, D.order = d ∧ Chosen P L D := by
  let D : Radix := ⟨d,1,1,hd,by decide,by decide⟩
  refine ⟨D,by simp [D,order,v],Or.inl ⟨rfl,rfl⟩,?_,?_⟩
  · simp only [D,order,v,mul_one]
    exact Nat.le_self_pow (by decide) d
  simp only [D,order,v,mul_one]
  rw [pow_two]
  exact Nat.mul_le_mul_left _
    (small.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by decide : 2 ≤ 4))))

lemma second_digit (hu : 0 < k) (eq : k*t = d) (big : P^2*L^3 ≤ d)
    (high : k^2 ≤ d*L*P^2) : L ≤ t := by
  have h : k^2 * L^2 ≤ k^2 * t^2 := by
    calc
      _ ≤ d*L*P^2*L^2 := Nat.mul_le_mul_right _ high
      _ = d*(P^2*L^3) := by ring
      _ ≤ d*d := Nat.mul_le_mul_left d big
      _ = _ := by rw [← eq];ring
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    (Nat.le_of_mul_le_mul_left h (by positivity))

theorem choose (hp : 0 < P) (hd : 0 < d) (hl : 0 < L) (sm : Smooth P d) :
    ∃ D : Radix, D.order = d ∧ Chosen P L D := by
  rcases le_total d (P^2*L^3) with small|large
  · exact unsplit hp hd small
  have ok : L ≤ d := by
    calc
      _ ≤ L^3 := Nat.le_self_pow (by decide) _
      _ ≤ P^2*L^3 := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ d := large
  obtain ⟨u,v',hu,hv,eq,lo,hi⟩ :=
    take_factors (k:=2) (t:=d*L) hp hd sm (by positivity)
      (by rw [pow_two];exact Nat.mul_le_mul_left _ ok)
  have lt := second_digit hu eq large hi
  have smv := sm.of_dvd (show v' ∣ d from ⟨u,eq.symm.trans (Nat.mul_comm ..)⟩)
  obtain ⟨h,w,hh,hw,eq',l,hp'⟩ := take_factors (k:=1) hp hv smv hl (by simpa using lt)
  simp only [pow_one] at l hp'
  let D : Radix := ⟨u,h,w,hu,hh,hw⟩
  have hv' : D.v = v' := eq'
  have size : D.order = d := by rw [order,hv'];exact eq
  refine ⟨D,size,Or.inr ⟨?_,l⟩,?_,?_⟩
  · rw [hv']
    change L*v' ≤ u
    apply Nat.le_of_mul_le_mul_left _ hu
    rw [show u * (L*v') = d*L by rw [← eq];ring,← pow_two]
    exact lo
  · rw [size,mul_pow]
    exact (Nat.le_mul_of_pos_right _ hl).trans
      (lo.trans (Nat.le_mul_of_pos_right _ (by change 0 < h^2;positivity)))
  rw [size,mul_pow]
  exact (Nat.mul_le_mul hi (Nat.pow_le_pow_left hp' 2)).trans_eq (by ring)

end AtgCheck.Route.Radix
