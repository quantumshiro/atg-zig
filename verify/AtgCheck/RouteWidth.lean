import AtgCheck.RouteSharp

/-! Width of the entire point configuration in §17.1. The
directions attaining support can be estimated on a triangle
containing every point, without a bound on the output count. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open Radix Event AtgCheck.Circuit
variable {K A V : Type}
open TensorRate.DiagonalPrice
open scoped RealInnerProductSpace

lemma affine :
    line η x = (1-x) • line η 0 + x • goal := by
  ext i
  fin_cases i <;> simp [line,goal,pt]
  ring

lemma height_small (hs : 3 ≤ s) (hn : 1 ≤ n) : height s n ≤ 1 := by
  have sp : 0 < s := by linarith
  have hn' : 0 < n := by linarith
  have one : 1 ≤ s^50*n := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hn
  have e : (height s n)^2 ≤ 1 := (height_sq sp hn').trans_le (inv_le_one_of_one_le₀ one)
  nlinarith

namespace Labels
variable [Fintype I] (T : Labels I)

def points (η : ℝ) : Finset Plane :=
  insert origin (insert goal (univ.image (fun i => line η (T.pos i))))

theorem on (η : ℝ) : (T.bundle η).On (T.points η) := by
  intro j
  change Option I at j
  rcases j with _|j
  · change ∀ b : Bool, side b ∈ _
    intro b
    cases b <;> simp [side,points]
  change ∀ b : Option Bool, T.site η (some j) b ∈ _
  rintro (_|b)
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_univ j)))
  cases b <;> simp [side,points,site]

theorem lower : 1 ≤ W (T.points η) := by
  have e : ({origin,goal} : Finset Plane) ⊆ T.points η := by simp [points]
  simpa only [W_pair,chord] using W_mono e

theorem upper (hη : 0 ≤ η) (small : η ≤ 1)
    (range : ∀ i, 0 ≤ T.pos i ∧ T.pos i ≤ 1) : W (T.points η) ≤ 3 := by
  let R : Finset Plane := {origin,line η 0,goal}
  have h : R.Nonempty := insert_nonempty _ _
  have here : (T.points η).Nonempty := insert_nonempty _ _
  apply le_trans (b:=W R)
  · apply W_le_support here h
    intro u
    have atR (p : Plane) (hp : p ∈ R) : ⟪u,p⟫ ≤ support R h u := Finset.le_sup' _ hp
    apply Finset.sup'_le
    intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · exact atR _ (by simp [R])
    rcases mem_insert.mp hp with rfl|hp
    · exact atR _ (by simp [R])
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    change ⟪u,line η (T.pos i)⟫ ≤ _
    rw [affine,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    have l := mul_le_mul_of_nonneg_left (atR (line η 0) (by simp [R]))
      (sub_nonneg.mpr (range i).2)
    have r := mul_le_mul_of_nonneg_left (atR goal (by simp [R])) (range i).1
    linarith only [l,r]
  have d : dist origin (line η 0) = η := by
    rw [← left (η:=η),line,← sq_eq_sq₀ dist_nonneg hη,sq]
    ring
  unfold R
  rw [W_triangle,dist_comm goal origin,chord]
  linarith only [d,small,dist_triangle (line η 0) origin goal,
    dist_comm (line η 0) origin,chord]

end Labels

namespace Space
variable {S : Space J K} {r t : ℕ} {T : Labels (Bank.Letters r t)}

lemma Sizes.range (u : S.Sizes A T s c) (hs : 3 ≤ s) (i : Bank.Letters r t) :
    1/3 ≤ T.pos i ∧ T.pos i ≤ 1 := by
  have w := (hierarchy hs).2.2.2.2
  rcases i with i|i
  · obtain ⟨l,h⟩ := u.first.interval hs i
    exact ⟨l,h.trans (by linarith)⟩
  obtain ⟨l,h⟩ := u.second.interval hs i
  exact ⟨le_trans (by norm_num) l,h.trans (by linarith)⟩

theorem Sizes.width (u : S.Sizes A T s c) (hs : 3 ≤ s) :
    1 ≤ W (T.points (height s (S.N A))) ∧ W (T.points (height s (S.N A))) ≤ 3 :=
  ⟨T.lower,T.upper (Real.sqrt_nonneg _) (height_small hs u.memory)
    (fun i => ⟨le_trans (by norm_num) (u.range hs i).1,(u.range hs i).2⟩)⟩

end Space
end AtgCheck.Route
