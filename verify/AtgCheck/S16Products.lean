import AtgCheck.S16Rounded

/-! Finite presentations of the low-price sum in Lemma 16.2. No
uniformity over the type or number of parameters is needed. -/
noncomputable section
namespace AtgCheck.Transfer
open Finset Radix
open scoped Classical ComplexConjugate
variable {X I J : Type} {s t d h : ℕ} {M A H U : ℝ}

abbrev Bound (I : Type) := (I → ℂ) → ℝ → Prop
abbrev Entries (I : Type) (t : ℕ) := Fin t → I

def tensor {K : Type} [CommMonoid K] (v : Fin t → I → K) (x : Entries I t) :=
  ∏ i, v i (x i)

/-- The price laws used below. Both the spectral and rank versions
admit the same upper bound of three on the logarithmic sum cost. -/
structure Laws (Q : Bound X) : Prop where
  scale : ∀ {v u} (c : ℂ), Q v u → Q (c • v) u
  sum : ∀ {J : Type} [Fintype J] [Nonempty J] {v : J → X → ℂ} {u : ℝ},
    (∀ j, Q (v j) u) → Q (∑ j, v j) (u + 3 * Real.logb 2 (Fintype.card J))

def Powers (P : Bound I) (Q : Bound (Entries I t)) :=
  ∀ (v : Fin t → I → ℂ) (w : Fin t → ℝ) (u : ℝ), (∀ i, P (v i) (w i)) →
    (∑ i, w i) ≤ u → Q (tensor v) u

structure Factor (P : Bound I) (d h : ℕ) (M : ℝ) where
  price : ℝ
  value : I → ℂ
  params : Type
  cert : Certificate P value price params
  fits : cert.Fits d h M

def paired (P : Bound I) : Bound I :=
  fun x w => P x w ∧ P (fun i => conj (x i)) w

def Factor.pair {P : Bound I} (v : Factor P d h M) : Factor (paired P) d h M where
  price := v.price
  value := v.value
  params := v.params
  cert := {
    φ := v.cert.φ
    z := v.cert.z
    represents := v.cert.represents
    valid := fun z => by
      refine ⟨v.cert.valid _,?_⟩
      have eq : (fun i => conj (v.cert.atPoint z i)) =
          v.cert.atPoint (fun j => conj (z j)) := by
        ext i
        simp [Certificate.atPoint,MvPolynomial.eval₂_eq]
      change P (fun i => conj (v.cert.atPoint z i)) v.price
      rw [eq]
      exact v.cert.valid _ }
  fits := ⟨v.fits.degree,v.fits.mass,v.fits.assignment⟩

structure Products (J : Type) (P : Bound I) (t d h : ℕ) (M u : ℝ) where
  factors : J → Fin t → Factor P d h M
  scalar : J → ℂ
  bound : ∀ j, ‖scalar j‖ ≤ M
  budget : ∀ j, ∑ i, (factors j i).price ≤ u

namespace Products
variable {P : Bound I} {Q : Bound (Entries I t)} [Fintype J]
    (p : Products J P t d h M U)

def value (x : Entries I t) :=
  ∑ j, p.scalar j * ∏ i, (p.factors j i).value (x i)

def degree (t d : ℕ) := 1+t*d
def mass (m t h : ℕ) := (m:ℝ)*(h:ℝ)^t

lemma substituted (hp : 0 ≤ M) (hm : M ≤ 2^s) (cost : Laws Q) (powers : Powers P Q) :
    ∃ w : J → ℂ → Entries I t → ℂ,
      (∀ j z, paired Q (w j z) U) ∧ ∀ x,
        Rounded s (M+1) (degree t d) (mass (Fintype.card J) t h)
          (p.value x) (fun z => ∑ j, w j z x) := by
  choose f valid approx using fun j i => (p.factors j i).pair.fits.substitute hp hm
  choose a ha using fun j => Rounded.atom hp hm (p.bound j)
  refine ⟨fun j z => a j z • tensor (fun i => f j i z),?_,?_⟩
  · intro j z
    refine ⟨cost.scale _ (powers _ _ _ (fun i => (valid j i z).1) (p.budget j)),?_⟩
    have eq : (fun x => conj ((a j z • tensor (fun i => f j i z)) x)) =
        conj (a j z) • tensor (fun i y => conj (f j i z y)) := by
      ext x
      simp [tensor]
    rw [eq]
    exact cost.scale _ (powers _ _ _ (fun i => (valid j i z).2) (p.budget j))
  intro x
  have factor (j : J) := Rounded.prod univ (fun _ => d) (fun _ => (h:ℝ))
    (fun i => (p.factors j i).value (x i)) (fun i z => f j i z (x i))
    (fun i _ => approx j i (x i))
  have term (j : J) : Rounded s (M+1) (degree t d) ((h:ℝ)^t)
      (p.scalar j * ∏ i, (p.factors j i).value (x i))
      (fun z => a j z * ∏ i, f j i z (x i)) := by
    simpa [degree,Factor.pair] using (ha j).mul (factor j)
  simpa [mass,value,tensor] using Rounded.sum univ (fun _ => (h:ℝ)^t)
    (fun j => p.scalar j * ∏ i, (p.factors j i).value (x i))
    (fun j z => a j z * ∏ i, f j i z (x i)) (fun j _ => term j)

end Products
end AtgCheck.Transfer
