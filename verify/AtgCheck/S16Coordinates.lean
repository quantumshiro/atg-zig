import AtgCheck.S16PrimeObstruction
import AtgCheck.S16Interpolation

/-! Coordinates in the power basis 1,b,…,b^r. A single transition
records multiplication by a numerator on that basis, followed by
reduction modulo the monic chart equation. The extra letter means
multiplication by the common denominator. -/
noncomputable section
namespace AtgCheck.Transfer.Chart
open OAI.NumberTheory.Transcendence Arith Multiplier Interpolation Finset Module NumberField
open scoped Classical NumberField
variable {K₀ K F I : Type} [Field K₀] [Field K] [Field F]
variable {n m b h W D t l : ℕ}


abbrev Letter (m : ℕ) := Option (Fin m)
abbrev Pattern (m D : ℕ) := Fin D → Letter m

def letter (x : Fin m → F) : Letter m → F
  | none => 1
  | some j => x j

def monomial (x : Fin m → F) (w : Pattern m D) := ∏ i, letter x (w i)

abbrev Family (I K : Type) (m D : ℕ) := I × Pattern m D → K

def evaluate (σ : K →+* F) (x : Fin m → F) (f : Family I K m D) (i : I) :=
  ∑ w, σ (f (i,w))*monomial x w

structure State (K : Type) (n b : ℕ) where
  coeff : K
  exp : Fin n → ℕ
  next : Nodes b

def State.value (p : State K n b) (σ : K →+* F) (a : Fin n → F) (z : F) :=
  σ p.coeff * (∏ i, a i ^ p.exp i) * z ^ p.next.val

structure Rules (K₀ : Type) (n m b h W : ℕ) where
  step : Letter m → Nodes b → Fin h → State K₀ n b
  degree : ∀ j k u i, (step j k u).exp i ≤ W

def Rules.constants (C : Rules K₀ n m b h W) :=
  fun i : Letter m × Nodes b × Fin h => (C.step i.1 i.2.1 i.2.2).coeff

structure Point (C : Rules K₀ n m b h W) (σ : K₀ →+* F) where
  a : Fin n → F
  z : F
  x : Fin m → F
  den : F
  nz : den ≠ 0
  reduce : ∀ j k, den*letter x j*z^k.val = ∑ u, (C.step j k u).value σ a z

variable (C : Rules K₀ n m b h W)

def walk : (l : ℕ) → Pattern m l → (Fin l → Fin h) → Nodes b → State K₀ n b
  | 0, _, _, k => ⟨1,fun _ => 0,k⟩
  | l+1, w, u, k =>
      let p := C.step (w 0) k (u 0)
      let q := walk l (Fin.tail w) (Fin.tail u) p.next
      ⟨p.coeff*q.coeff,p.exp+q.exp,q.next⟩

theorem degree (w : Pattern m l) (u : Fin l → Fin h) (k : Nodes b) (i) :
    (walk C l w u k).exp i ≤ l*W := by
  induction l generalizing k with
  | zero => simp [walk]
  | succ l ih =>
    rw [walk,add_mul,one_mul,add_comm (l*W)]
    exact add_le_add (C.degree ..) (ih _ _ _)

variable {C} {σ : K₀ →+* F}

theorem product (p : Point C σ) (w : Pattern m l) (k : Nodes b) :
    p.den^l*monomial p.x w*p.z^k.val =
      ∑ u, (walk C l w u k).value σ p.a p.z := by
  induction l generalizing k with
  | zero =>
    simp [walk,State.value,monomial]
  | succ l ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (l+1) => Fin h)),Fintype.sum_prod_type]
    have e : monomial p.x w = letter p.x (w 0) * monomial p.x (Fin.tail w) := by
      rw [monomial,Fin.prod_univ_succ]; rfl
    rw [e,pow_succ,show ∀ a b c d e : F, a*b*(c*d)*e = (b*c*e)*(a*d) by intros;ring,
      p.reduce,sum_mul]
    apply sum_congr rfl
    intro u _
    let q := C.step (w 0) k u
    change q.value σ p.a p.z * _ = _
    rw [State.value,mul_assoc,mul_comm (p.z^_),ih,mul_sum]
    apply sum_congr rfl
    intro v _
    rw [show (Fin.consEquiv (fun _ : Fin (l+1) => Fin h)) (u,v) = Fin.cons u v from rfl]
    simp only [walk,Fin.cons_zero,Fin.tail_cons,State.value,map_mul,Pi.add_apply,
      pow_add,prod_mul_distrib,q]
    ring

end AtgCheck.Transfer.Chart
