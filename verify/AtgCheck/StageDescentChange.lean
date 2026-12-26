import AtgCheck.StageDescentGrid

noncomputable section
namespace AtgCheck.StageDescent
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Finset Filter
open scoped Classical Topology

/-! Corrections from different descents share the same denominator
and the same terminal price bound. They remain separate until the
end, when the logarithmic sum charge is paid once. -/
variable {X : Type}

abbrev Price (X : Type) := (X → ℝ) → ℝ → Prop

structure Laws (P : Price X) (width : ℝ) : Prop where
  nonneg : 0 ≤ width
  zero : ∀ v, P 0 v
  mono : ∀ ⦃x u v⦄, P x u → u ≤ v → P x v
  scale : ∀ ⦃x u⦄ (a : ℝ), P x u → P (a • x) u
  sum : ∀ {J : Type} [Fintype J] [Nonempty J] {v : J → X → ℝ} {u : ℝ},
    (∀ j, P (v j) u) → P (∑ j, v j) (u + width * Real.logb 2 (Fintype.card J))

structure Change (P : Price X) (r : ℝ) (p q b m : ℕ) (x y : X → ℝ) where
  Index : Type
  [finite : Fintype Index]
  term : Index → X → ℝ
  count : Fintype.card Index ≤ m
  paid (i) : P (term i) r
  grid (i u) : Grid 2 (-(b:ℤ)) (term i u)
  approx (u) : Close p q (x u) (y u + ∑ i, term i u)

attribute [instance] Change.finite

namespace Change
variable {P : Price X} {r W : ℝ} {p q b m n : ℕ} {x y z : X → ℝ}

def clean (P : Price X) (r : ℝ) (b : ℕ) (h : ∀ u, Close p q (x u) (y u)) :
    Change P r p q b 0 x y where
  Index := Empty
  term i := i.elim
  count := by simp
  paid i := i.elim
  grid i := i.elim
  approx u := by simpa using h u

def weaken (a : Change P r p q b m x y) {p' q' b' m' : ℕ}
    (hp : p' ≤ p) (hq : q' ≤ q) (hb : b ≤ b') (hm : m ≤ m') :
    Change P r p' q' b' m' x y where
  Index := a.Index
  term := a.term
  count := a.count.trans hm
  paid := a.paid
  grid i u := (a.grid i u).weaken Rail.radix (by omega)
  approx u := (a.approx u).weaken hp hq

def trans (a : Change P r p (q+1) b m x y) (d : Change P r p (q+1) b n y z) :
    Change P r p q b (m+n) x z where
  Index := a.Index ⊕ d.Index
  term := Sum.elim a.term d.term
  count := (Fintype.card_sum ..).le.trans (Nat.add_le_add a.count d.count)
  paid := Sum.rec a.paid d.paid
  grid := Sum.rec a.grid d.grid
  approx u := by
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    rw [add_comm (∑ i, a.term i u),← add_assoc]
    exact (a.approx u).triangle ((d.approx u).right _)

def correction (a : Change P r p q b m x y) := ∑ i, a.term i

lemma price (a : Change P r p q b m x y) (law : Laws P W) :
    P a.correction (r + W * Real.logb 2 m) := by
  cases isEmpty_or_nonempty a.Index with
  | inl h => simpa [correction] using law.zero (r+W*Real.logb 2 m)
  | inr h =>
    apply law.mono (law.sum a.paid)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast a.count)) law.nonneg)

/-- Read off the two errors, the dyadic denominator and the combined
price bound for the entire correction. -/
theorem split (a : Change P r p q b m x y) (law : Laws P W) :
    ∃ C G L : X → ℝ, x-y = C+G+L ∧ P C (r+W*Real.logb 2 m) ∧
      (∀ u, Grid 2 (-(b:ℤ)) (C u)) ∧ (∀ u, Grid 2 p (G u)) ∧
      ∀ u, ‖L u‖ ≤ ((2:ℝ)^q)⁻¹ := by
  choose g hg le using a.approx
  refine ⟨a.correction,g,x-(y+a.correction)-g,by abel,a.price law,?_,hg,?_⟩
  · intro u
    rw [correction,Finset.sum_apply]
    exact Grid.sum (fun i _ => a.grid i u)
  intro u
  simpa only [Pi.sub_apply,Pi.add_apply,correction,Finset.sum_apply] using le u

end Change
end AtgCheck.StageDescent
