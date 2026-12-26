import AtgCheck.Rank

/-! The block layout is the mathematical interface supplied by rank_proof.Blocks.
A noncrossing label contributes to α or β. Crossing assignments form ι. -/
namespace AtgCheck
open OAI.NumberTheory.Transcendence.Tensor.Robust
open scoped Matrix Matrix.Norms.Frobenius
open Matrix

variable {m n α β ι : Type}

/-- Zero rows and columns are allowed on both sides of the cut. -/
structure BlockLayout (α β ι : Type) [DecidableEq ι] (Y : Matrix m n ℂ) where
  row : α × ι ↪ m
  col : β × ι ↪ n
  value : ∀ a i b j, Y (row (a,i)) (col (b,j)) = if i = j then 1 else 0
  zero_row : ∀ x, x ∉ Set.range row → ∀ y, Y x y = 0
  zero_col : ∀ y, y ∉ Set.range col → ∀ x, Y x y = 0

namespace BlockLayout
variable [DecidableEq ι] {Y : Matrix m n ℂ} (L : BlockLayout α β ι Y)

theorem identity_block (a : α) (b : β) :
    Y.submatrix (fun i => L.row (a,i)) (fun j => L.col (b,j)) = 1 := by
  ext i j
  exact (L.value _ _ _ _).trans Matrix.one_apply.symm

def entries : (α × β) × ι × ι ↪ m × n where
  toFun p := (L.row (p.1.1,p.2.1), L.col (p.1.2,p.2.2))
  inj' := by
    rintro ⟨⟨a,b⟩,i,j⟩ ⟨⟨c,d⟩,k,l⟩ h
    have hr := L.row.injective (congrArg Prod.fst h)
    have hc := L.col.injective (congrArg Prod.snd h)
    simp_all

variable [Fintype n] [Fintype ι] [Nonempty α] [Nonempty β]

include L in
theorem exact_rank : Y.rank = Fintype.card ι := by
  obtain ⟨a⟩ := ‹Nonempty α›
  obtain ⟨b⟩ := ‹Nonempty β›
  let U := Y.submatrix id (fun i => L.col (b,i))
  let V := Y.submatrix (fun i => L.row (a,i)) id
  have h : Y = U * V := by
    ext x y
    by_cases hx : x ∈ Set.range L.row
    · obtain ⟨⟨c,i⟩, rfl⟩ := hx
      by_cases hy : y ∈ Set.range L.col
      · obtain ⟨⟨d,j⟩, rfl⟩ := hy
        simp [Matrix.mul_apply, U, V, L.value]
      · simp [Matrix.mul_apply, U, V, L.zero_col _ hy]
    · simp [Matrix.mul_apply, U, V, L.zero_row _ hx]
  apply le_antisymm
  · rw [h]
    exact (Matrix.rank_mul_le_left _ _).trans U.rank_le_card_width
  · have hr := Y.rank_submatrix_le (fun i => L.row (a,i)) (fun i => L.col (b,i))
    rwa [L.identity_block, Matrix.rank_one] at hr

end BlockLayout

theorem frobenius_entries [Fintype m] [Fintype n] (Y : Matrix m n ℂ) :
    ‖Y‖^2 = ∑ p : m × n, ‖Y p.1 p.2‖^2 := by
  rw [Matrix.frobenius_norm_def, Fintype.sum_prod_type]
  simp_rw [Real.rpow_two, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (by positivity)

namespace BlockLayout
variable [Fintype m] [Fintype n] [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
  {Y : Matrix m n ℂ} (L : BlockLayout α β ι Y)

def block (A : Matrix m n ℂ) (p : α × β) :=
  A.submatrix (fun i => L.row (p.1,i)) (fun j => L.col (p.2,j))

theorem block_sum (A : Matrix m n ℂ) :
    ∑ p, ‖L.block A p‖^2 ≤ ‖A‖^2 := by
  rw [frobenius_entries A]
  have h := sum_on_embedding L.entries (fun p => ‖A p.1 p.2‖^2) (fun _ => sq_nonneg _)
  rw [Fintype.sum_prod_type] at h
  simp_rw [frobenius_entries]
  exact h

include L in
theorem norm_squared : ‖Y‖^2 = (Fintype.card (α × β):ℝ) * Fintype.card ι := by
  have h : ∀ p ∉ Set.range L.entries, ‖Y p.1 p.2‖^2 = 0 := by
    rintro ⟨x,y⟩ hxy
    by_cases hx : x ∈ Set.range L.row
    · by_cases hy : y ∈ Set.range L.col
      · obtain ⟨⟨a,i⟩,rfl⟩ := hx
        obtain ⟨⟨b,j⟩,rfl⟩ := hy
        exact (hxy ⟨((a,b),i,j),rfl⟩).elim
      · simp [L.zero_col y hy]
    · simp [L.zero_row x hx]
  rw [frobenius_entries, ← Fintype.sum_of_injective L.entries L.entries.injective
    (fun p => ‖Y (L.entries p).1 (L.entries p).2‖^2) _ h (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  change (∑ p : α × β, ∑ ij : ι × ι, ‖Y (L.row (p.1,ij.1)) (L.col (p.2,ij.2))‖^2) = _
  simp only [Fintype.sum_prod_type]
  simp [L.value, apply_ite (norm : ℂ → ℝ), ite_pow, mul_assoc]

variable [Nonempty α] [Nonempty β]

theorem good_block (E : Matrix m n ℂ) (ε : ℝ) (herr : ‖E‖^2 ≤ ε^2 * ‖Y‖^2) :
    ∃ p, ‖L.block E p‖^2 ≤ ε^2 * Fintype.card ι := by
  by_contra! h
  have hs := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun p _ => h p)
  have ha := hs.trans_le ((L.block_sum E).trans herr)
  rw [L.norm_squared, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ha
  linarith

end BlockLayout


/-- Theorem 2.1, for any finite flattening with the specified layout.
The logarithm and the Frobenius norm are real, with no rounding hypothesis. -/
theorem two_error_bound [Fintype m] [Fintype n] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (Y Z G E : Matrix m n ℂ) (L : BlockLayout α β ι Y) (hY : Y = Z + G + E)
    (q b : ℕ) (hq : 0 < q)
    (hz : ∀ i j, DivBy (Z i j) (-(b:ℤ))) (hg : ∀ i j, DivBy (G i j) q)
    (ε : ℝ) (he : 0 ≤ ε) (hlt : ε < 1) (herr : ‖E‖ ≤ ε * ‖Y‖) :
    (1 - ε^2) * Y.rank * (q - Real.logb 2 (1 + ε / √(1 - ε^2))) /
      (q + (b:ℝ)) ≤ Z.rank := by
  have herr' := pow_le_pow_left₀ (norm_nonneg _) herr 2
  rw [mul_pow] at herr'
  obtain ⟨p, hp⟩ := L.good_block E ε herr'
  have hE : 1 - (L.block Z p + L.block G p) = L.block E p := by
    have hh : L.block Y p = L.block Z p + L.block G p + L.block E p := by
      conv_lhs => arg 2; rw [hY]
      rfl
    rw [show L.block Y p = 1 from L.identity_block _ _] at hh
    exact sub_eq_iff_eq_add'.mpr hh
  rw [← hE] at hp
  rw [L.exact_rank]
  apply (block_rank_bound (L.block Z p) (L.block G p) q b hq
    (fun i j => hz _ _) (fun i j => hg _ _) ε he hlt hp).trans
  exact_mod_cast Z.rank_submatrix_le (fun i => L.row (p.1,i)) (fun j => L.col (p.2,j))


/-- Validation of finite lookup tables emitted by Zig using decidable
propositions over the rationals. -/
noncomputable def tables [DecidableEq ι] (X : Matrix m n ℚ)
    (r : α × ι → m) (c : β × ι → n)
    (hr : ∀ i j, r i = r j → i = j)
    (hc : ∀ i j, c i = c j → i = j)
    (hv : ∀ a i b j, X (r (a,i)) (c (b,j)) = if i = j then 1 else 0)
    (hx : ∀ x, (∀ p, r p ≠ x) → ∀ y, X x y = 0)
    (hy : ∀ y, (∀ p, c p ≠ y) → ∀ x, X x y = 0) :
    BlockLayout α β ι (X.map (Rat.castHom ℂ)) where
  row := ⟨r, fun {_ _} => hr _ _⟩
  col := ⟨c, fun {_ _} => hc _ _⟩
  value := by
    intro a i b j
    change Rat.castHom ℂ (X (r (a,i)) (c (b,j))) = _
    rw [hv]
    split <;> simp
  zero_row := by
    intro x h y
    simp [Matrix.map_apply, hx x (fun p h' => h ⟨p,h'⟩)]
  zero_col := by
    intro y h x
    simp [Matrix.map_apply, hy y (fun p h' => h ⟨p,h'⟩)]

end AtgCheck
