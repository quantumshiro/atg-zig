import AtgCheck.Coordinates
import OAI.NumberTheory.Transcendence.TensorRate.Hull

/-! Uniform finite barycenters obtained using OpenAI's complete CAT(0)
hull. The target can be shared by the original and all averaged maps. -/
noncomputable section
namespace AtgCheck.Poincare
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Finset
open scoped BigOperators Classical
local instance : Laws := Laws.hwAssembled

open OAI.NumberTheory.Transcendence Schanuel CAT
variable {X A Y : Type} [Fintype X] [Fintype A]

variable [MetricSpace Y]

lemma double (x y z : Y) :
    dist x z^2 ≤ 2*(dist x y^2+dist z y^2) := by
  have h := pow_le_pow_left₀ dist_nonneg (dist_triangle x y z) 2
  rw [dist_comm y z] at h
  linarith [sq_nonneg (dist x y-dist z y)]

lemma triple (x y z u : Y) :
    dist x u^2 ≤ 3*(dist x y^2+dist y z^2+dist u z^2) := by
  have h := pow_le_pow_left₀ dist_nonneg (dist_triangle4 x y z u) 2
  rw [dist_comm z u] at h
  linarith [sq_nonneg (dist x y-dist y z),sq_nonneg (dist x y-dist u z),
    sq_nonneg (dist y z-dist u z)]

def scatter (f : X → Y) := 𝔼 i, 𝔼 j, dist (f i) (f j)^2

lemma compare [Nonempty X] (f g : X → Y) :
    scatter f ≤ 3*(2*(𝔼 i, dist (f i) (g i)^2) + scatter g) := by
  have h := expect_le_expect (s:=univ) fun i _ => expect_le_expect (s:=univ)
    fun j _ => triple (f i) (g i) (g j) (f j)
  simp only [← mul_expect,expect_add_distrib,Fintype.expect_const] at h
  unfold scatter
  linarith

variable [Space Y] [CompleteSpace Y] [Nonempty A]

def mse (f : A → Y) (z : Y) := 𝔼 a, dist (f a) z^2

lemma exists_center (f : A → Y) :
    ∃ y, ∀ z, mse f y + dist y z^2 ≤ mse f z := by
  have q : Quad Set.univ (mse f) := by
    intro a _ b _ t
    have h := expect_le_expect (s:=univ) fun i _ =>
      quad_dist Set.univ (f i) (Set.mem_univ a) (Set.mem_univ b) t
    simp only [expect_sub_distrib,expect_add_distrib,← mul_expect,Fintype.expect_const] at h
    exact h
  have cv : Geoconvex (Set.univ : Set Y) := by unfold Geoconvex; intros; exact Set.mem_univ _
  have low : BddBelow (mse f '' Set.univ) := by
    refine ⟨0,?_⟩
    rintro _ ⟨y,_,rfl⟩
    exact expect_nonneg fun _ _ => sq_nonneg _
  have cont : Continuous (mse f) := by
    unfold mse
    simp only [Fintype.expect_eq_sum_div_card]
    fun_prop
  have closed (r : ℝ) : IsClosed {x ∈ Set.univ | mse f x ≤ r} := by
    simpa using (isClosed_le cont (continuous_const (y:=r)))
  have ne : (Set.univ : Set Y).Nonempty :=
    ⟨f (Classical.arbitrary A),Set.mem_univ _⟩
  obtain ⟨y,hy,h⟩ := q.exists_min cv isComplete_univ ne low closed
  exact ⟨y,fun z => q.variance cv hy h (Set.mem_univ z)⟩

def center (f : A → Y) := Classical.choose (exists_center f)

theorem variance (f : A → Y) (z : Y) :
    mse f (center f) + dist (center f) z^2 ≤ mse f z :=
  Classical.choose_spec (exists_center f) z

end AtgCheck.Poincare
