import AtgCheck.ReportMoment

/-! The first passing report is chosen before the private words are
read, even when the list contains repetitions. -/
noncomputable section
namespace AtgCheck.Repack.Grid
open Finset Walsh
open scoped BigOperators Classical
variable {H I J V : Type} [Field H] [Fintype H] [Fintype I] [Fintype V] [Nonempty V]
variable (c : Grid H V) (f : V → Rows H I) (M : J → H →+ Bits I) (x D : ℝ)

structure Row (r : ℕ) where
  sum : ℝ
  squares : ℝ
  stripes : Fin r → ℝ
  raw : ℝ

def record (p : Pick H J) (v : V) : Row c.R :=
  ⟨rowSum (f v), ∑ q, ∑ i, (f v q i)^2,
    fun i => ∑ l, work (f v) M (c.stripe i) p l, c.raw f M p v⟩

def marked (v cap : ℝ) {r : ℕ} (row : Row r) :=
  ∃ i, v * row.sum + cap < v * r * row.stripes i

def passes (L cap D : ℝ) (b : V → Row c.R) :=
    ((univ.filter (fun v => marked (Fintype.card V) cap (b v))).card:ℝ) *
        Fintype.card H ≤ 2 * Fintype.card V * D^2 * c.R^2 ∧
    (∑ v, L * (L * (b v).raw - (c.t v:ℝ) * (b v).sum^2)) ≤
      4 * L^2 * ∑ v, (b v).squares

lemma marks (p : Pick H J) :
    univ.filter (fun v => marked (Fintype.card V)
      (Fintype.card V * lanes H I * x) (c.record f M p v)) =
    bad f c.stripe x p := by
  ext v
  rw [bad, mem_filter, mem_filter]
  simp only [mem_univ, true_and, marked, record]
  refine exists_congr fun i => ?_
  rw [slice_sum, row_mean, c.stripe_size, lanes, ← c.height, Nat.cast_mul]
  have pos : 0 < (Fintype.card V:ℝ) * c.R * Fintype.card (Bits I) := by
    have := c.rpos
    positivity
  conv_rhs => rw [← mul_lt_mul_iff_right₀ pos]
  ring_nf

def qualifies (p : Pick H J) :=
    ((bad f c.stripe x p).card:ℝ)*Fintype.card H ≤
      2*Fintype.card V*D^2*c.R^2 ∧
    deviations f c.groups M p ≤ 4*squared f

theorem public_test (p : Pick H J) :
    c.passes (lanes H I) (Fintype.card V * lanes H I * x) D (c.record f M p) ↔
      c.qualifies f M x D p := by
  rw [passes,qualifies,marks]
  apply and_congr_right'
  simp only [record, recover, ← mul_sum, deviations, squared]
  rw [mul_comm 4, mul_assoc]
  exact mul_le_mul_iff_right₀ (by unfold lanes; positivity)

theorem first [Fintype J] [Nonempty J] {n : ℕ}
    (enum : Fin n → Pick H J) (full : Function.Surjective enum)
    (sm : Smooth M (1/c.R)) (hx : 0<x)
    (rms : ∑ v, rms2 (f v) ≤ Fintype.card V * (D*x)^2) :
    ∃! i : Fin n, c.qualifies f M x D (enum i) ∧
      ∀ j, c.passes (lanes H I) (Fintype.card V * lanes H I * x) D
        (c.record f M (enum j)) → i ≤ j := by
  simp only [public_test]
  obtain ⟨p,h⟩ := choice f c.shape sm hx rms
  obtain ⟨j,rfl⟩ := full p
  let s := univ.filter fun i => c.qualifies f M x D (enum i)
  have hs : s.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  let i := s.min' hs
  have qi : c.qualifies f M x D (enum i) := (mem_filter.mp (s.min'_mem hs)).2
  have lt (j) (q : c.qualifies f M x D (enum j)) : i ≤ j :=
    s.min'_le _ (mem_filter.mpr ⟨mem_univ _,q⟩)
  exact ⟨i,⟨qi,lt⟩,fun k hk => le_antisymm (hk.2 _ qi) (lt _ hk.1)⟩

end AtgCheck.Repack.Grid
