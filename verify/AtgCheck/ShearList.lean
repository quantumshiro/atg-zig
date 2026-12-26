import AtgCheck.MixedRows

/-! Multiplication in a larger binary field, followed by projection
onto the low bits. A single short list works for every high difference. -/
noncomputable section
namespace AtgCheck.Walsh
open Finset
open scoped BigOperators Classical
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def form (b : Bits I) : Bits I →+ ZMod 2 where
  toFun := dot b
  map_zero' := by simp [dot]
  map_add' x y := by simp [dot,mul_add,sum_add_distrib]

def transpose (A : Bits K →+ Bits I) (b : Bits I) (k : K) :=
  dot b (A (Pi.single k 1))

theorem pull (A : Bits K →+ Bits I) (b : Bits I) (x : Bits K) :
    wave b (A x) = wave (transpose A b) x := by
  let f := (form b).comp A
  change sign (f x) = sign (∑ i, transpose A b i*x i)
  apply congrArg sign
  have s := congrArg f (univ_sum_single x)
  rw [map_sum] at s
  rw [← s]
  apply sum_congr rfl
  intro i _
  have alt : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide
  rcases alt (x i) with h|h
  · simp [h]
  · rw [h,mul_one];rfl

theorem onto {A : Bits K →+ Bits I} (ha : Function.Surjective A)
    {b : Bits I} (hb : b≠0) : transpose A b ≠ 0 := by
  obtain ⟨y,hy⟩ := opposite hb
  obtain ⟨x,rfl⟩ := ha y
  intro eq
  rw [pull,eq,zero] at hy
  norm_num at hy

variable {r : ℕ} {l : List (Bits K)}

theorem tested (h : Bias.Good r nonconstant l) (hr : 0<r) (hn : 0<l.length)
    {A : Bits K →+ Bits I} (ha : Function.Surjective A)
    {b : Bits I} (hb : b≠0) :
    |𝔼 i : Fin l.length, wave b (A l[i.val])| ≤ 1/r := by
  let m : Mask K := ⟨transpose A b,onto ha hb⟩
  have h₁ := h m
  simp only [Fintype.expect_eq_sum_div_card,pull,Fintype.card_fin,
    Fin.sum_univ_fun_getElem l (wave (transpose A b))]
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg l.length (α:=ℝ)),
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact h₁

variable {F H : Type} [Field F] [AddCommGroup H]
  (code : Bits K ≃+ F) (hi : H →+ F) (lo : F →+ Bits I)

def shear (a : Bits K) : H →+ Bits I :=
  lo.comp ((AddMonoidHom.mulLeft (code a)).comp hi)

def symbol (x : H) : Bits K →+ Bits I :=
  lo.comp ((AddMonoidHom.mulRight (hi x)).comp code.toAddMonoidHom)

omit [Fintype I] [Fintype K] in
lemma field_onto (inj : Function.Injective hi) (sur : Function.Surjective lo)
    {x : H} (hx : x ≠ 0) : Function.Surjective (symbol code hi lo x) := by
  intro y
  obtain ⟨z,rfl⟩ := sur y
  have h : hi x ≠ 0 := by
    intro bad
    exact hx (inj (bad.trans (map_zero hi).symm))
  refine ⟨code.symm (z / hi x),?_⟩
  change lo (code _ * hi x) = lo z
  rw [AddEquiv.apply_symm_apply,div_mul_cancel₀ _ h]

theorem field_list (inj : Function.Injective hi) (sur : Function.Surjective lo)
    (h : Bias.Good r nonconstant l) (hr : 0<r) (hn : 0<l.length)
    {x : H} (hx : x ≠ 0) {b : Bits I} (hb : b≠0) :
    |𝔼 i : Fin l.length, wave b (shear code hi lo l[i.val] x)| ≤ 1/r :=
  tested h hr hn (field_onto code hi lo inj sur hx) hb

end AtgCheck.Walsh
