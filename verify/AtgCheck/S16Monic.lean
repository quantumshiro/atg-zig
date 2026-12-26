import AtgCheck.S16Encode

/-! A monic chart produces all the required multiplication matrices
by division with remainder in K₀[a][z]. Fixed coordinates use a
common denominator and arbitrary polynomial numerators. -/
noncomputable section
namespace AtgCheck.Transfer.Chart
open OAI.NumberTheory.Transcendence Arith Multiplier Interpolation Finset Module NumberField
open scoped Classical NumberField
variable {K₀ K F I : Type} [Field K₀] [Field K] [Field F]
variable {n m b h W D t l : ℕ}

open Polynomial

structure MonicChart (K₀ : Type) [Field K₀] (n m b : ℕ) where
  den : MvPolynomial (Fin n) K₀
  num : Fin m → Polynomial (MvPolynomial (Fin n) K₀)
  equation : Polynomial (MvPolynomial (Fin n) K₀)
  monic : equation.Monic
  degree : equation.natDegree = b+1

namespace MonicChart
variable (C : MonicChart K₀ n m b)

def numerator : Letter m → Polynomial (MvPolynomial (Fin n) K₀)
  | none => Polynomial.C C.den
  | some j => C.num j

def reduced (j : Letter m) (k : Nodes b) :=
  (C.numerator j * X^k.val) %ₘ C.equation

lemma reduced_degree (j : Letter m) (k : Nodes b) : (C.reduced j k).natDegree < b+1 := by
  have ne : C.equation ≠ 1 := by
    intro h
    have a := C.degree
    simp [h] at a
  exact (natDegree_modByMonic_lt _ C.monic ne).trans_eq C.degree

abbrev MatrixIndex (m b : ℕ) := Letter m × Nodes b × Nodes b

def matrix : Polys (MatrixIndex m b) K₀ n :=
  fun p => (C.reduced p.1 p.2.1).coeff p.2.2.val

def bound := univ.sup (fun j => (C.matrix j).totalDegree)

lemma bounded (j) : (C.matrix j).totalDegree ≤ C.bound :=
  le_sup (f:=fun j => (C.matrix j).totalDegree) (mem_univ j)

abbrev Branch := Nodes b × Pattern n C.bound

def arity := Fintype.card C.Branch

instance : NeZero C.arity := ⟨Fintype.card_ne_zero⟩

def branch : Fin C.arity ≃ Nodes b × Pattern n C.bound :=
  (Fintype.equivFin C.Branch).symm

def linearize (f : Polys (MatrixIndex m b) K₀ n) (e : Fin h ≃ Nodes b × Pattern n W) :
    Rules K₀ n m b h W where
  step j k u := ⟨encode f W ((j,k,(e u).1),(e u).2),
    (content (e u).2), (e u).1⟩
  degree _ _ _ _ := bound_content _ _

def rules := linearize C.matrix C.branch

variable (σ : K₀ →+* F) (a : Fin n → F) (z : F)

def baseMap := MvPolynomial.eval₂Hom σ a

def coordinates (j : Fin m) :=
  (C.num j).eval₂ (baseMap σ a) z / (baseMap σ a C.den)

def specialized := Polynomial.map (baseMap σ a) C.equation

lemma linear_sum (f : Polys (MatrixIndex m b) K₀ n) (e : Fin h ≃ Nodes b × Pattern n W)
    (d : ∀ i, (f i).totalDegree ≤ W) (j : Letter m) (k : Nodes b) :
    (∑ i : Nodes b, MvPolynomial.eval₂ σ a (f (j,k,i)) * z^i.val) =
      ∑ u, ((linearize f e).step j k u).value σ a z := by
  refine Eq.trans ?_ (Equiv.sum_comp e.symm
    (fun u => ((linearize f e).step j k u).value σ a z))
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [←eval_encode f d σ a (j,k,i),evaluate,sum_mul]
  apply sum_congr rfl
  intro w _
  rw [←content_eval,Finsupp.prod_fintype _ _ (by simp)]
  simp only [linearize,State.value,Equiv.apply_symm_apply]

lemma expansion (j : Letter m) (k : Nodes b) :
    (C.reduced j k).eval₂ (baseMap σ a) z =
      ∑ u, (C.rules.step j k u).value σ a z := by
  rw [eval₂_eq_sum_range' _ (C.reduced_degree j k),Finset.sum_range]
  exact linear_sum σ a z C.matrix C.branch C.bounded j k

lemma equation_at (hd : baseMap σ a C.den ≠ 0) (root : (C.specialized σ a).eval z = 0)
    (j : Letter m) (k : Nodes b) :
    baseMap σ a C.den * letter (C.coordinates σ a z) j * z^k.val =
      ∑ u, (C.rules.step j k u).value σ a z := by
  rw [specialized,eval_map] at root
  have first : baseMap σ a C.den * letter (C.coordinates σ a z) j =
      (C.numerator j).eval₂ (baseMap σ a) z := by
    cases j with
    | none => simp [numerator,letter]
    | some j => exact mul_div_cancel₀ _ hd
  rw [←expansion,first,reduced,modByMonic_eq_sub_mul_div,eval₂_sub,eval₂_mul,eval₂_mul,
    root,zero_mul,sub_zero,eval₂_pow,eval₂_X]

def point (hd : baseMap σ a C.den ≠ 0) (root : (C.specialized σ a).eval z = 0) :
    Point C.rules σ where
  a := a
  z := z
  x := C.coordinates σ a z
  den := baseMap σ a C.den
  nz := hd
  reduce := C.equation_at σ a z hd root

end MonicChart
end AtgCheck.Transfer.Chart
