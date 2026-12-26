import AtgCheck.Tilt

/-! Average squared distances of pairs that differ only on a given
set of coordinates. -/
noncomputable section
namespace AtgCheck.Poincare
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Finset
open scoped BigOperators Classical
local instance : Laws := Laws.hwAssembled

variable {I G : Type} [AddCommGroup G] [Fintype I] [Fintype G]
  (p : Price ℚ (I → G)) {s : Finset I} {t : ℝ}

abbrev Pair (I G : Type) := (I → G) × (I → G)

lemma pair {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    (𝔼 y, f y) = 𝔼 a, 𝔼 b, f (a,b) := by rw [← univ_product_univ, expect_product]

def mask (s : Finset I) (x : I → G) (i : I) := if i ∈ s then x i else 0

omit [Fintype I] [Fintype G] in
lemma bin (bit : ∀ a : G, a+a = 0) (x : I → G) : x+x = 0 := by ext i; exact bit _

omit [Fintype G] in
lemma full (s : Finset I) (x : I → G) : mask s x + mask sᶜ x = x := by
  ext i
  by_cases h : i ∈ s <;> simp [mask,h]

omit [Fintype I] [Fintype G] in
lemma mask_add (s : Finset I) (x y : I → G) :
    mask s (x+y) = mask s x + mask s y := by
  ext i
  by_cases h : i ∈ s <;> simp [mask,h]

omit [Fintype I] [Fintype G] in
lemma at_one (x : I → G) (i : I) :
    mask {i} x = Pi.single i (x i) := by
  ext j
  by_cases h : j = i <;> simp [mask,h]

omit [Fintype I] [Fintype G] in
lemma pieces (s : Finset I) (x : I → G) : ∑ i ∈ s, mask {i} x = mask s x := by
  ext j
  simp [Finset.sum_apply,mask]

omit [Fintype G] in
lemma entire (x : I → G) : mask univ x = x := by ext i; simp [mask]

def F (s : Finset I) (y : Pair I G) : ℝ := hop p y.2 (y.2 + mask s y.1)
def V (s : Finset I) := 𝔼 y, F p s y
def W := ∑ i : I, V p {i}
def loss := W p - V p univ

lemma avg (s : Finset I) :
    V p s = 𝔼 h, shift (hop p) (mask s h) := by
  rw [V,pair]
  rfl

lemma global : V p univ = 𝔼 x, 𝔼 y, hop p x y := by
  rw [avg,pairs]
  simp only [entire,shift]

lemma nonneg (s : Finset I) : 0 ≤ V p s :=
  expect_nonneg (fun _ _ => sq_nonneg _)

lemma axes : 0 ≤ W p := sum_nonneg fun _ _ => nonneg _ _

variable (bit : ∀ a : G, a+a = 0)
include bit

lemma split (s : Finset I) :
    V p univ ≤ V p s + V p sᶜ := by
  rw [avg,avg,avg,← expect_add_distrib]
  apply expect_le_expect
  intro h _
  rw [entire]
  exact le_trans (le_of_eq (congrArg (shift (hop p)) (full s h).symm))
    ((square_hop p).subadd (bin bit) ..)

lemma piece_bound (s : Finset I) : V p s ≤ ∑ i ∈ s, V p {i} := by
  simp only [avg]
  rw [← expect_sum_comm]
  apply expect_le_expect
  intro x _
  have h := (square_hop p).grid (bin bit) (fun i : I => mask {i} x) s
  rw [pieces] at h
  exact h

lemma total (s : Finset I) : V p s + V p sᶜ ≤ W p := by
  exact (add_le_add (piece_bound p bit s) (piece_bound p bit sᶜ)).trans_eq
    (sum_add_sum_compl s (fun i => V p {i}))

lemma remaining (s : Finset I) : V p s ≤ W p :=
  le_trans (le_add_of_nonneg_right (nonneg _ sᶜ)) (total p bit s)

lemma deficit : 0 ≤ loss p := sub_nonneg.mpr (piece_bound p bit univ)

lemma tight (s : Finset I) : |V p s - ∑ i ∈ s, V p {i}| ≤ loss p := by
  rw [abs_of_nonpos (sub_nonpos.mpr (piece_bound p bit s))]
  have h : V p univ ≤ V p s + ∑ i ∈ sᶜ, V p {i} :=
    (split p bit s).trans (by gcongr; exact piece_bound p bit sᶜ)
  unfold loss W
  rw [← sum_add_sum_compl s]
  linarith

end AtgCheck.Poincare
