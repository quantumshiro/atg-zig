import AtgCheck.GateSweep

/-! Split each leg into fixed-size blocks without requiring its dimension
to be a power of two. The total number of blocks includes the padding. -/
noncomputable section
namespace AtgCheck.Motion
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open scoped Classical Pointwise RealInnerProductSpace


variable {I P : Type} {D : I → Type} [Fintype I] [∀ i, Fintype (D i)]

structure Chunks (D : I → Type) (P : Type) where
  B : Type
  fin : Fintype B
  owner : B → I
  code : ∀ j, D (owner j) → P
  separates : ∀ x y : (∀ i, D i), (∀ j, code j (x (owner j)) = code j (y (owner j))) → x = y

attribute [instance] Chunks.fin

lemma leg_bits :
    bits (∀ i, D i) ≤ ∑ i, bits (D i) := by
  cases isEmpty_or_nonempty (∀ i, D i) with
  | inl h =>
    rw [bits_subsingleton]
    exact Finset.sum_nonneg fun _ _ => bits_nonneg _
  | inr h =>
    have : ∀ i, Nonempty (D i) := fun i => ⟨(Classical.choice h) i⟩
    exact (bits_pi D).le

lemma padded (A : Type) [Fintype A] {h : ℕ} (hh : 0 < h) :
    Nonempty (A ↪ (Fin ⌈bits A / h⌉₊ → Fin (2^h))) := by
  apply Function.Embedding.nonempty_of_card_le
  have le : bits A ≤ bits (Fin ⌈bits A / h⌉₊ → Fin (2^h)) := by
    rw [bits_fun,Gate.symbol_bits,Nat.card_fin]
    exact (div_le_iff₀ (Nat.cast_pos.mpr hh)).mp (Nat.le_ceil _)
  have card := (card_le_rpow_bits A).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) le)
  rw [rpow_bits] at card
  exact_mod_cast card

lemma cut (D : I → Type) [∀ i, Fintype (D i)] {h : ℕ} (hh : 0 < h) :
    ∃ u : Chunks D (Fin (2^h)), (Fintype.card u.B : ℝ) ≤
      (∑ i, bits (D i)) / h + Fintype.card I := by
  let e := fun i => Classical.choice (padded (D i) hh)
  let u : Chunks D (Fin (2^h)) := {
    B := Σ i, Fin ⌈bits (D i) / h⌉₊
    fin := inferInstance
    owner := Sigma.fst
    code j x := e j.1 x j.2
    separates x y a := funext fun i => (e i).injective (funext fun j => a ⟨i,j⟩)
  }
  refine ⟨u,?_⟩
  simp only [u,Fintype.card_sigma,Fintype.card_fin,Nat.cast_sum,Finset.sum_div]
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (Nat.ceil_lt_add_one (div_nonneg (bits_nonneg (D i)) (Nat.cast_nonneg h))).le)
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    using bound

end AtgCheck.Motion
