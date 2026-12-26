import AtgCheck.BlockMoment

/-! Centering identities for the two levels of averaging. A translation
of a low coset does not affect its contribution to the slice test. -/
noncomputable section
namespace AtgCheck.Repack
open Finset Walsh
open scoped BigOperators Classical
variable {H I J V : Type} [Field H] [Fintype H] [Fintype I] [Fintype J] [Fintype V]

lemma variance_id [Nonempty I] (g : I → ℝ) (c : ℝ) :
    (𝔼 i, (g i-c)^2) = (𝔼 i, g i^2)-2*(𝔼 i, g i)*c+c^2 := by
  simp only [sub_sq,expect_add_distrib,expect_sub_distrib,← expect_mul,← mul_expect,
    Fintype.expect_const]

lemma row_le (g : Bits I → ℝ) : mean g ^ 2 ≤ area g := by
  have h : 0 ≤ 𝔼 i, (g i-mean g)^2 := expect_nonneg fun _ _ => sq_nonneg _
  rw [variance_id] at h
  unfold area mean
  unfold mean at h
  linarith

variable (f : Rows H I)

def μ (f : Rows H I) := 𝔼 i, mean (f i)
def center (f : Rows H I) : Rows H I := fun x i => f x i-μ f

omit [Field H] in
lemma row_shift (x) : mean (center f x) = mean (f x)-μ f := by
  simp only [center,mean,expect_sub_distrib,Fintype.expect_const]

lemma centered : Centered (center f) := by
  simp only [Centered,row_shift,expect_sub_distrib,Fintype.expect_const,μ,sub_self]

lemma decomposition : rms2 (center f) = rms2 f - μ f^2 := by
  have sub (x) : area (center f x) = area (f x)-2*mean (f x)*μ f+μ f^2 := variance_id _ _
  simp only [rms2,sub,expect_add_distrib,expect_sub_distrib,← expect_mul,
    ← mul_expect,Fintype.expect_const,μ]
  ring

lemma centered_le : rms2 (center f) ≤ rms2 f :=
  (decomposition f).le.trans (sub_le_self _ (sq_nonneg _))

lemma average_le : (𝔼 x, (mean (center f x))^2) ≤ rms2 f :=
  (avg_mono fun _ => row_le _).trans (centered_le f)

variable (M : J → H →+ Bits I)

def work (g : Finset H) (p : Pick H J) (i : Bits I) :=
  ∑ x ∈ g, atLane f M p i x

def slice (g : Finset H) (p : Pick H J) :=
  ∑ x ∈ g, mean (f (send p.1 p.2.1 x))

omit [Fintype H] [Fintype J] in
lemma low_coset (g : Finset H) (p : Pick H J) :
    (𝔼 i, work f M g p i) = slice f g p := by
  rw [slice,show (𝔼 i, work f M g p i) =
    ∑ x ∈ g, 𝔼 i, atLane f M p i x from expect_sum_comm _ _ _]
  exact sum_congr rfl fun x _ =>
    Fintype.expect_equiv (Equiv.addRight (M p.2.2 x)) _ _ fun _ => rfl

omit [Fintype J] in
lemma group_center (g : Finset H) (p : Pick H J) (i : Bits I) :
    work (center f) M g p i = work f M g p i - g.card*μ f := by
  simp only [work,atLane,center,sum_sub_distrib,sum_const,nsmul_eq_mul]

omit [Fintype J] in
lemma slice_center (g : Finset H) (p : Pick H J) :
    slice (center f) g p = slice f g p - g.card*μ f := by
  simp only [slice,row_shift,sum_sub_distrib,sum_const,nsmul_eq_mul]

lemma expected_slice [Nonempty J] (g : Finset H) :
    (𝔼 p : Pick H J, (slice (center f) g p)^2) ≤ g.card*rms2 f := by
  rw [pick_avg]
  simp only [slice,Fintype.expect_const]
  exact (variance g _ (centered f)).trans
    (mul_le_mul_of_nonneg_left (average_le f) (by positivity))

end AtgCheck.Repack
