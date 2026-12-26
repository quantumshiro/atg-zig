import AtgCheck.RoutePlane

/-! Piecewise linear routes with a cumulative path length. Charging
by differences makes every subdivision valid, even when consecutive
operations do not consult the same part of the memory. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
variable {u v t r h f g m : ℝ}

structure Track where
  y : ℝ → ℝ
  paid : ℝ → ℝ

namespace Track
variable {p q : Track}

def point (p : Track) (η x : ℝ) := pt η x (p.y x)

structure Covers (p : Track) (η a u b v t : ℝ) : Prop where
  forward : a ≤ b
  start : p.y a = u
  finish : p.y b = v
  low : ∀ x, a ≤ x → x ≤ b → 0 ≤ p.y x ∧ p.y x ≤ 1
  charge : p.paid b - p.paid a = t
  spans : ∀ x z, a ≤ x → x ≤ z → z ≤ b →
    dist (p.point η x) (p.point η z) ≤ p.paid z - p.paid x

def link (p q : Track) (x : ℝ) : Track :=
  ⟨fun i => if i ≤ x then p.y i else q.y i,
   fun i => if i ≤ x then p.paid i else q.paid i-q.paid x+p.paid x⟩

lemma joinLeft (l : a ≤ x) :
    (p.link q x).y a = p.y a ∧ (p.link q x).paid a = p.paid a := by
  simp [link,l]

lemma joinRight (e : p.y x = q.y x) (l : x ≤ b) :
    (p.link q x).y b = q.y b ∧
    (p.link q x).paid b = q.paid b-q.paid x+p.paid x := by
  rcases l.eq_or_lt with rfl|lt
  · simp [link,e]
  simp [link,not_le.mpr lt]

theorem Covers.join (l : p.Covers η a u b v t) (r : q.Covers η b v c h f) :
    (p.link q b).Covers η a u c h (t+f) := by
  have e := l.finish.trans r.start.symm
  refine ⟨l.forward.trans r.forward,(joinLeft l.forward).1.trans l.start,
    (joinRight e r.forward).1.trans r.finish,?_,?_,?_⟩
  · intro i left right
    rcases le_total i b with d|d
    · rw [(joinLeft d).1]
      exact l.low _ left d
    rw [(joinRight e d).1]
    exact r.low _ d right
  · rw [(joinRight e r.forward).2,(joinLeft l.forward).2]
    linarith only [l.charge,r.charge]
  intro i j left middle right
  by_cases early : j ≤ b
  · simp only [point,(joinLeft early).1,(joinLeft early).2,(joinLeft (middle.trans early)).1,
      (joinLeft (middle.trans early)).2]
    exact l.spans _ _ left middle early
  by_cases late : b ≤ i
  · simp only [point,(joinRight e late).1,(joinRight e late).2,
      (joinRight e (late.trans middle)).1,(joinRight e (late.trans middle)).2]
    exact (r.spans _ _ late middle right).trans_eq (by ring)
  have first := le_of_not_ge late
  have last := le_of_not_ge early
  have h : q.point η b = p.point η b := by rw [point,point,e]
  have h₁ := l.spans _ _ left first le_rfl
  have h₂ := r.spans _ _ le_rfl last right
  rw [h] at h₂
  have tri := (dist_triangle (p.point η i) (p.point η b) (q.point η j)).trans
    (add_le_add h₁ h₂)
  rw [point,point,(joinLeft first).1,(joinLeft first).2,(joinRight e last).1,(joinRight e last).2]
  exact tri.trans_eq (by ring)

def straight (η u m : ℝ) : Track :=
  ⟨fun x => u+m*x,fun x => x*√(1+(η*m)^2)⟩

lemma line_distance (le : a ≤ b) :
    dist (pt η a (u+m*a)) (pt η b (u+m*b)) =
      (straight η u m).paid b - (straight η u m).paid a := by
  simp only [straight,← sub_mul]
  have h : 0 ≤ b-a := sub_nonneg.mpr le
  rw [← sq_eq_sq₀ dist_nonneg (by positivity),sq,mul_pow,
    Real.sq_sqrt (by positivity)]
  ring

lemma linear (le : a ≤ b) (l : u + m*a = x) (r : u + m*b = y)
    (lx : 0 ≤ x) (hx : x ≤ 1) (ly : 0 ≤ y) (hy : y ≤ 1) :
    (straight η u m).Covers η a x b y (dist (pt η a x) (pt η b y)) := by
  refine ⟨le,l,r,?_,?_,?_⟩
  · intro i left right
    change 0 ≤ u+m*i ∧ u+m*i ≤ 1
    rcases le_total 0 m with pos|neg
    · constructor <;> linarith only [mul_le_mul_of_nonneg_left left pos,
        mul_le_mul_of_nonneg_left right pos,l,r,lx,hy]
    constructor <;> linarith only [mul_le_mul_of_nonpos_left left neg,
      mul_le_mul_of_nonpos_left right neg,l,r,hx,ly]
  · rw [← l,← r,line_distance le]
  intro i j _ ij _
  exact (line_distance ij).le

def connect (η a u b v : ℝ) :=
  straight η (u-(v-u)/(b-a)*a) ((v-u)/(b-a))

lemma segment (le : a < b) (lu : 0 ≤ u) (hu : u ≤ 1) (lv : 0 ≤ v) (hv : v ≤ 1) :
    (connect η a u b v).Covers η a u b v (dist (pt η a u) (pt η b v)) := by
  refine linear le.le (by ring) ?_ lu hu lv hv
  have h : b-a ≠ 0 := sub_ne_zero.mpr le.ne'
  field_simp
  ring

end Track
end AtgCheck.Route
