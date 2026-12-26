import OAI.NumberTheory.HeckeWeil.Flats.Euc.Parallel

/-! The signed axes of Figure 4. Exact squared distances, and the uniform error of measuring a short displacement by a long link. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

def flip (u : Axis k) : Axis k := (!u.1,u.2)

@[simp] lemma flip_flip (u : Axis k) : flip (flip u) = u := by simp [flip]

def dir (u : Axis k) : Space k := if u.1 then -unit u.2 else unit u.2

@[simp] lemma unit_dir (u : Axis k) : ‖dir u‖ = 1 := by
  simp only [dir]
  split <;> simp

@[simp] lemma dir_flip (u : Axis k) : dir (flip u) = -dir u := by
  rcases u with ⟨_|_,j⟩ <;> simp [dir,flip]

def component (u : Axis k) (x : Space k) := inner ℝ x (dir u)

lemma component_eq (u : Axis k) (x : Space k) :
    component u x = if u.1 then -x u.2 else x u.2 := by
  simp only [component,dir,unit]
  split <;> simp [EuclideanSpace.inner_single_right]

@[simp] lemma component_flip (u : Axis k) (x : Space k) :
    component (flip u) x = -component u x := by simp [component]

lemma component_sub (u : Axis k) (x y : Space k) :
    component u (x-y) = component u x - component u y := inner_sub_left ..

lemma component_le (u : Axis k) (x : Space k) : |component u x| ≤ ‖x‖ := by
  simpa [component] using abs_real_inner_le_norm x (dir u)

lemma signed_squares (x : Space k) :
    ∑ u : Axis k, (max (component u x) 0)^2 = ‖x‖^2 := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib,EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun i _ => ?_
  simp only [component_eq,Real.norm_eq_abs,sq_abs,Bool.false_eq_true,if_false,if_true]
  rcases le_total 0 (x i) with h|h
  · rw [max_eq_right (neg_nonpos.mpr h),max_eq_left h]; ring
  · rw [max_eq_left (neg_nonneg.mpr h),max_eq_right h]; ring

lemma perp {u v : Axis k} (h : u.2 ≠ v.2) : dist (dir u) (dir v) = √2 := by
  have z : inner ℝ (dir u) (dir v) = 0 := by
    change component v (dir u) = 0
    rw [component_eq]
    unfold dir unit
    split_ifs <;> simp [EuclideanSpace.single,h.symm]
  apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
  rw [dist_eq_norm,norm_sub_sq_real,z,unit_dir,unit_dir,Real.sq_sqrt (by norm_num)]
  ring

lemma compare_rays (u v : Axis k) (r s : ℝ) :
    (r^2-r*s) + (s^2-r*s) + r*s*dist (dir u) (dir v)^2 =
    dist (r • dir u) (s • dir v)^2 := by
  rw [dist_eq_norm,dist_eq_norm,norm_sub_sq_real,norm_sub_sq_real,
    real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,unit_dir,unit_dir,
    mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  ring

lemma estimate (u : Axis k) (x : Space k) (hR : 0 < R) (hx : 2*‖x‖ ≤ R) :
    |‖x + R • dir u‖ - R - component u x| ≤ ‖x‖^2 / R := by
  have a := abs_le.mp (component_le u x)
  have z : 0 ≤ R + component u x := by linarith
  have sq : ‖x + R • dir u‖^2 = ‖x‖^2 + 2*R*component u x + R^2 := by
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul_of_nonneg hR.le,unit_dir]
    unfold component
    ring
  have s : (component u x)^2 ≤ ‖x‖^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (component_le u x) 2
  have lo : R + component u x ≤ ‖x + R • dir u‖ :=
    le_of_sq_le_sq (by nlinarith) (norm_nonneg _)
  rw [abs_of_nonneg (by linarith),le_div_iff₀ hR]
  nlinarith [mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ R+2*component u x by linarith)]

/-- A point on one ray, including its origin. -/
structure Ray (k : ℕ) where
  axis : Axis k
  radius : ℝ
  nonneg : 0 ≤ radius

def Ray.loc (x : Ray k) := x.radius • dir x.axis

def origin (k : ℕ) [NeZero k] : Ray k := ⟨(false,0),0,le_rfl⟩

@[simp] lemma origin_radius [NeZero k] : (origin k).radius = 0 := rfl

@[simp] lemma origin_loc [NeZero k] : (origin k).loc = 0 := zero_smul _ _

end AtgCheck.Probe
