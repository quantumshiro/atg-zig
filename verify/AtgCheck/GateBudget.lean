import AtgCheck.BlockPrice

/-! Uniform size, error amplification and pricing thresholds for the grid. -/
noncomputable section
namespace AtgCheck.Motion
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open scoped Classical Pointwise RealInnerProductSpace

variable {P : Type}

lemma Gate.row_size [Fintype P] (g : Gate P) :
    ∃ w : ℝ, 0 ≤ w ∧ ∀ k i j u v, ‖g.row k i j u v‖ ≤ 2 ^ w := by
  let size (x : g.Alt × P × P × g.Reg × g.Reg) :=
    ‖g.row x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2‖
  obtain ⟨r,hr⟩ := Finite.bddAbove_range size
  obtain ⟨w,hw⟩ := pow_unbounded_of_one_lt r (by norm_num : (1:ℝ) < 2)
  refine ⟨w,Nat.cast_nonneg _,fun k i j u v => ?_⟩
  rw [Real.rpow_natCast]
  exact le_trans (hr (Set.mem_range_self (f := size) (k,i,j,u,v))) hw.le

lemma Chunks.growth {I E : Type} {D : I → Type}
    (c : Chunks D P) (g : Gate P) (a b : I → E) {w : ℝ}
    (hw : ∀ k i j u v, ‖g.row k i j u v‖ ≤ 2 ^ w)
    (k : c.B → g.Alt) (y : Chunks.X D × (c.tags g a b).Index) (x : Chunks.X D) :
    ‖c.kernel g a b k y x‖ ≤ 2 ^ (w * Fintype.card c.B : ℝ) := by
  rw [kernel,norm_prod,Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  have h := Finset.prod_le_prod (s := Finset.univ) (fun _ _ => norm_nonneg _)
    (fun j _ => hw (k j) (c.code j (y.1 (c.owner j))) (c.code j (x (c.owner j)))
      (y.2 j (left c g a b j)) (y.2 j (right c g a b j)))
  simpa using h

lemma choose_scale {R ε D W : ℝ} (hr : 0 ≤ R) (he : 0 < ε) (hd : 0 ≤ D) (hw : 0 ≤ W)
    (i : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ b : ℝ,
      b ≤ R*n/↑(m*m : ℕ) + i →
      b * (D * (2*m+2)) + W * (b * (m+1)) ≤ ε * n := by
  let L := 2*D+W
  have hL : 0 ≤ L := by unfold L; positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (4*R*L/ε)
  have pos : (0:ℝ) < m := lt_of_le_of_lt (by positivity) hm
  have hp : 0 < m := by exact_mod_cast pos
  have one : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hp)
  have lead : R * ((m+1)*L) ≤ ε/2 * ↑(m*m : ℕ) := by
    rw [Nat.cast_mul]
    have h₁ := mul_le_mul_of_nonneg_right (div_lt_iff₀ he |>.mp hm).le pos.le
    have h₂ := mul_le_mul_of_nonneg_left one (mul_nonneg hr hL)
    linarith
  obtain ⟨n₀,hn⟩ := exists_nat_gt (2*i*((m+1)*L)/ε)
  have pos₀ := lt_of_le_of_lt (by positivity : (0:ℝ) ≤ _) hn
  refine ⟨m,hp,n₀,by exact_mod_cast pos₀,?_⟩
  intro n h b bound
  have c : (i:ℝ)*((m+1)*L) ≤ ε/2 * n := by
    have f := (div_lt_iff₀ he).mp (hn.trans_le (Nat.cast_le.mpr h))
    linarith
  have d : R*n/↑(m*m : ℕ)*((m+1)*L) ≤ ε/2 * n := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right lead (Nat.cast_nonneg (α := ℝ) n)]
  calc
    _ = b * ((m+1)*L) := by unfold L; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ ((m:ℝ)+1)*L)).trans
      (by rw [add_mul]; linarith only [c,d])

lemma cap_bound {R A B w b x : ℝ} (hr : 0 ≤ R) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hw : 0 ≤ w) {i m n C : ℕ} (hm : 0 < m) (hn : 0 < n) (hx : x ≤ R*n)
    (blocks : b ≤ R*n/↑(m*m : ℕ) + i) (nonneg : 0 ≤ b)
    (cap : R + (R+i)*(A+B+w) ≤ C) :
    b * B ≤ (C:ℝ)*n ∧ b * A + x + w * b ≤ (C:ℝ)*n := by
  have hi : (i:ℝ) ≤ i*n := le_mul_of_one_le_right (by positivity)
    (by exact_mod_cast (show 1 ≤ n from hn))
  have bnd : b ≤ (R+i)*n := by
    rw [add_mul]
    exact blocks.trans (add_le_add (div_le_self (by positivity)
      (by exact_mod_cast (show 1 ≤ m*m from Nat.mul_pos hm hm))) hi)
  have dom : R*n + b*(A+B+w) ≤ (C:ℝ)*n := by
    apply le_trans _ (mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg n))
    linarith [mul_le_mul_of_nonneg_right bnd (by positivity : 0 ≤ A+B+w)]
  constructor
  · linarith [mul_nonneg hr (Nat.cast_nonneg (α := ℝ) n),mul_nonneg nonneg ha,mul_nonneg nonneg hw]
  linarith [mul_nonneg nonneg hb]

end AtgCheck.Motion
