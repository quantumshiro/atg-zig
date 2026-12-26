import AtgCheck.FeedbackCosts

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

open StageDescent.Series
namespace Budget

open Balance
scoped instance (n : ℕ) : NeZero (T n) := ⟨Tpos.ne'⟩
variable (b : Budget)

def divisor := 128*2^b.r
def ρ := (b.divisor:ℝ)⁻¹

lemma divisor_pos : 0 < b.divisor := by unfold divisor; positivity
lemma rho_pos : 0 < b.ρ := inv_pos.mpr (Nat.cast_pos.mpr b.divisor_pos)
lemma rho_le : b.ρ ≤ 1 := inv_le_one_of_one_le₀
  (show (1:ℝ) ≤ b.divisor by exact_mod_cast b.divisor_pos)

lemma groups (d : ℕ) :
    Slow J (fun n => (((h n*(2*b.divisor)+1)^d:ℕ):ℝ)) := by
  simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using
    ((hslow.mul (Slow.const J (2*b.divisor))).add (Slow.const J 1)).pow d

lemma singleton (n : ℕ) : power J 0.6 n < V n := by
  rw [←realPower]
  have p : 1 < (V n:ℝ) := by
    rw [V,Nat.cast_pow,Nat.cast_ofNat]
    exact one_lt_pow₀ (by norm_num) (hpos (n:=n)).ne'
  exact (Real.rpow_lt_rpow_of_exponent_lt p (by norm_num : (0.6:ℝ) < 1)).trans_eq
    (Real.rpow_one _)

/-- The number of coordinates is fixed independently of the number
of tasks and of n. The same cyclic allocation works for all coordinates. -/
theorem allocation (D : Type) [Fintype D] :
    ∀ᶠ n in atTop, ∀ (I : Type) [Fintype I] [LinearOrder I] (w : I → D → ℕ),
    (∀ i d, (w i d:ℝ) ≤ power J 0.6 n) → ∃ g : I → D → Bin (h n) b.divisor,
    ∀ (a : Fin (T n)) (d : D),
      |load g (fun i => w i d) a - mean (T n) (fun i => w i d)| ≤
        b.ρ * mean (T n) (fun i => w i d) + power J 0.7 n := by
  have t := Spare.overhead (b.groups (Fintype.card D)) (by norm_num : (0.6:ℝ)<0.7)
  filter_upwards [t.le] with n hn
  intro I _ _ w hi
  have size (i d) : w i d < 2^(h n) :=
    (show w i d < V n by exact_mod_cast (hi i d).trans_lt (singleton n))
  obtain ⟨g,hg⟩ := Balance.joint (T:=T n) b.divisor_pos w size power.pos.le hi
  exact ⟨g,fun a d => (hg a d).trans (add_le_add le_rfl hn)⟩

theorem moves : ∀ᶠ n in atTop,
    (2:ℝ)*b.k*(b.ρ*b.p n+power J 0.7 n) ≤ b.limit n / (16*(T n:ℝ)) := by
  have hh := (Spare.smaller Tslow b.A (by norm_num : (0.7:ℝ)<1)).const
    (show 0 < 2*(b.k:ℝ) by have := b.dimension; positivity)
  filter_upwards [b.eventual,b.pins _ hh (1/32) (by norm_num)] with n g k
  have ht := Nat.cast_pos (α:=ℝ) |>.mpr (Tpos (n:=n))
  have pos := b.rho_pos
  have u : (b.k:ℝ)*b.p n*T n ≤ (e b.A n:ℝ) := by
    exact_mod_cast g.valid.upper
  have eq : b.ρ * e b.A n = (b.limit n:ℝ)/128 := by
    rw [←g.exact,ρ,divisor,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
    norm_num
    ring
  rw [le_div_iff₀ (by positivity)]
  linarith only [eq,mul_le_mul_of_nonneg_left u pos.le,k,Nat.cast_nonneg (α:=ℝ) (b.limit n)]

theorem spare_incident : ∀ᶠ n in atTop,
    power J 0.7 n ≤ b.limit n / (16*(T n:ℝ)) := by
  filter_upwards [b.pins _ (Spare.smaller Tslow b.A
    (by norm_num : (0.7:ℝ)<1)) (1/16) (by norm_num)] with n h
  have ht := Nat.cast_pos (α:=ℝ) |>.mpr (Tpos (n:=n))
  rw [le_div_iff₀ (by positivity)]
  linarith only [h]

end Budget
end AtgCheck.Feedback
