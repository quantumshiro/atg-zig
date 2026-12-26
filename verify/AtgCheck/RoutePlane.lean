import AtgCheck.SoftSum

/-! Section 17.2. The Figure 5 polylines in the actual Euclidean plane.
Vertical coordinates in the definitions are measured in units of η. The
distance estimates have explicit remainders for finite scales. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}

def pt (η x y : ℝ) : Plane := !₂[x, η*y]
def origin : Plane := pt 0 0 0
def goal : Plane := pt 0 1 0
def line (η x : ℝ) := pt η x (1-x)
def rise (η x : ℝ) := pt η x (x/2)
def hub (η δ : ℝ) := rise η (2/3-δ)
def label (η x : ℝ) :=
  (dist origin (line η x) + dist (line η x) goal + 1)/2

lemma left : pt η 0 0 = origin := by simp [pt,origin]
lemma right : pt η 1 0 = goal := by simp [pt,goal]
lemma elbow : rise η (2/3) = line η (2/3) := by
  unfold rise line
  rw [show (2/3:ℝ)/2 = 1-2/3 by norm_num]

lemma sq : dist (pt η a b) (pt η x y) ^ 2 = (x-a)^2 + η^2*(y-b)^2 := by
  simp [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,pt,Real.dist_eq]
  ring

lemma chord : dist origin goal = 1 := by
  have e := sq (η:=0) (x:=1) (y:=0) (a:=0) (b:=0)
  rw [left,right] at e
  exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp (by simpa using e)

lemma horizontal : x-a ≤ dist (pt η a b) (pt η x y) := by
  apply (le_abs_self _).trans
  rw [← sq_le_sq₀ (abs_nonneg _) dist_nonneg,sq_abs,sq]
  exact le_add_of_nonneg_right (by positivity)

lemma distance_upper (dx : a < x) (parabola : (y-b)^2 ≤ 2*(x-a)*c) :
    dist (pt η a b) (pt η x y) ≤ (x-a) + η^2*c := by
  have h := mul_le_mul_of_nonneg_left parabola (sq_nonneg η)
  apply le_of_mul_le_mul_left _ (show 0 < 2*(x-a) by linarith)
  nlinarith only [sq (η:=η) (a:=a) (b:=b) (x:=x) (y:=y),h,
    sq_nonneg (dist (pt η a b) (pt η x y) - (x-a))]

lemma distance_lower (dx : (1:ℝ)/4 ≤ x-a) (dy : (y-b)^2 ≤ 1)
    (parabola : 2*(x-a)*c ≤ (y-b)^2) :
    (x-a) + η^2*c - 8*η^4 ≤ dist (pt η a b) (pt η x y) := by
  have m : dist (pt η a b) (pt η x y) ≤ (x-a) + η^2*2 :=
    distance_upper (by linarith) (by linarith)
  have e := (sq_le_sq₀ (sub_nonneg.mpr (horizontal (η:=η) (a:=a) (x:=x) (b:=b) (y:=y))) (show 0 ≤ η^2*2 by positivity)).mpr
    (show dist (pt η a b) (pt η x y) - (x-a) ≤ η^2*2 by linarith only [m])
  apply le_of_mul_le_mul_left _ (show 0 < 2*(x-a) by linarith)
  nlinarith only [e,sq (η:=η) (a:=a) (b:=b) (x:=x) (y:=y),
    mul_le_mul_of_nonneg_left parabola (sq_nonneg η),
    mul_le_mul_of_nonneg_right dx (show 0 ≤ η^4 by positivity)]

lemma line_step (h : x ≤ y) :
    dist (line η x) (line η y) ≤ (y-x) + η^2*((y-x)/2) := by
  rcases h.eq_or_lt with rfl|h
  · simp
  exact distance_upper h (by ring_nf; exact le_rfl)

lemma rise_step (h : x ≤ y) :
    dist (rise η x) (rise η y) ≤ (y-x) + η^2*((y-x)/8) := by
  rcases h.eq_or_lt with rfl|h
  · simp
  exact distance_upper h (by ring_nf; exact le_rfl)

lemma last_step (h : x ≤ 1) :
    dist (line η x) goal ≤ (1-x) + η^2*((1-x)/2) := by
  have l := line_step (η:=η) h
  rw [show line η 1 = goal by simp [line,right]] at l
  exact l

lemma label_A (lo : 1/3 ≤ x) (hi : x ≤ 1/3+ε) (small : ε ≤ 1/12) :
    1 + η^2*(1/2-3*ε) - 8*η^4 ≤ label η x := by
  have p : (1-x)^2 ≤ 1 := by nlinarith
  have r := distance_lower (a:=0) (x:=x) (b:=0) (y:=1-x) (η:=η) (c:=2/3-4*(x-1/3))
    (by linarith) (by simpa using p) (by nlinarith [sq_nonneg (3*x-1)])
  have t := distance_lower (a:=x) (x:=1) (b:=1-x) (y:=0) (η:=η) (c:=(1-x)/2)
    (by linarith) (by nlinarith only [p]) (by ring_nf; exact le_rfl)
  rw [left] at r
  rw [right] at t
  unfold label line
  linarith only [r,t,mul_le_mul_of_nonneg_left hi (sq_nonneg η),
    mul_le_mul_of_nonneg_left lo (sq_nonneg η)]

lemma label_B (lo : 2/3 ≤ x) (hi : x ≤ 2/3+ε) (small : ε ≤ 1/12) :
    1 + η^2*(1/8-3*ε) - 8*η^4 ≤ label η x := by
  have p : (1-x)^2 ≤ 1 := by nlinarith
  have r := distance_lower (a:=0) (x:=x) (b:=0) (y:=1-x) (η:=η) (c:=1/12-5/8*(x-2/3))
    (by linarith) (by simpa using p) (by nlinarith [sq_nonneg (3*x-2)])
  have t := distance_lower (a:=x) (x:=1) (b:=1-x) (y:=0) (η:=η) (c:=(1-x)/2)
    (by linarith) (by nlinarith only [p]) (by ring_nf; exact le_rfl)
  rw [left] at r
  rw [right] at t
  unfold label line
  linarith only [r,t,mul_le_mul_of_nonneg_left hi (sq_nonneg η),
    mul_le_mul_of_nonneg_left lo (sq_nonneg η)]

/-- Cost of a wire through prescribed bends, before multiplying by bits. -/
def via (z : Plane) : Plane → List Plane → ℝ
  | p, [] => dist p z
  | p, q :: more => dist p q + via z q more

def costC (η δ : ℝ) := via goal origin [hub η δ,line η (2/3)]
def costD (η δ : ℝ) := via goal origin [hub η δ]
def costE (η : ℝ) := via goal origin [line η (1/3),line η (2/3)]
def costF (η δ x : ℝ) := via goal origin [line η (1/3),line η x,hub η δ]
def costAux (η δ x : ℝ) :=
  via goal origin [line η (1/3),line η x,hub η δ,line η (2/3)]
def costB (η : ℝ) := via goal origin [line η (2/3)]

lemma from_origin :
    dist origin (line η (1/3)) ≤ 1/3 + η^2*(2/3) := by
  rw [← left (η:=η),line]
  simpa using distance_upper (η:=η) (x:=1/3) (a:=0) (b:=0) (y:=1-1/3) (c:=2/3)
    (by norm_num) (by norm_num)

lemma up_to_hub (small : δ ≤ 1/32) :
    dist origin (hub η δ) ≤ (2/3-δ) + η^2*((2/3-δ)/8) := by
  have e := rise_step (η:=η) (x:=0) (y:=2/3-δ) (by linarith)
  rw [show rise η 0 = origin by simp [rise,left],sub_zero] at e
  exact e

lemma from_hub (pos : 0 ≤ δ) :
    dist (hub η δ) (line η (2/3)) ≤ δ + η^2*(δ/8) := by
  have e := rise_step (η:=η) (x:=2/3-δ) (y:=2/3) (by linarith)
  rw [elbow,sub_sub_cancel] at e
  exact e

lemma through_B : costB η ≤ 1 + η^2*(1/4) := by
  have e := rise_step (η:=η) (x:=0) (y:=2/3) (by linarith)
  rw [show rise η 0 = origin by simp [rise,left],elbow] at e
  simp only [costB,via]
  linarith only [e,last_step (η:=η) (x:=2/3) (by norm_num)]

lemma hub_to_goal (pos : 0 ≤ δ) :
    dist (hub η δ) goal ≤ (1-(2/3-δ)) + η^2*((1-(2/3-δ))/2-3*δ/2+4*δ^2) := by
  rw [← right (η:=η),hub,rise]
  apply distance_upper (by linarith)
  nlinarith only [sq_nonneg δ,show 0 ≤ δ^3 by positivity]

lemma into_hub (small : δ ≤ 1/32) (hi : x ≤ 1/3+1/12) :
    dist (line η x) (hub η δ) ≤
      (2/3-δ-x) + η^2*((2/3-δ-x)/2+3*δ/2+7*δ^2) := by
  apply distance_upper (by linarith)
  nlinarith only [mul_le_mul_of_nonneg_right
    (show 1/6 ≤ 2/3-δ-x by linarith) (sq_nonneg δ),sq_nonneg δ]

lemma controller_C (pos : 0 ≤ δ) (small : δ ≤ 1/32) :
    costC η δ ≤ 1 + η^2*(1/4) := by
  simp only [costC,via]
  linarith only [up_to_hub (η:=η) small,from_hub (η:=η) pos,
    last_step (η:=η) (x:=2/3) (by norm_num)]

/-- Keeping the linear saving in δ leaves a useful margin. -/
lemma controller_D (pos : 0 ≤ δ) (small : δ ≤ 1/32) :
    costD η δ ≤ 1 + η^2*(1/4-δ) := by
  simp only [costD,via]
  linarith only [up_to_hub (η:=η) small,hub_to_goal (η:=η) pos,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left small pos) (sq_nonneg η)]

lemma follower_E :
    costE η ≤ 1 + η^2 := by
  simp only [costE,via]
  linarith only [from_origin (η:=η),line_step (η:=η) (x:=1/3) (y:=2/3) (by norm_num),
    last_step (η:=η) (x:=2/3) (by norm_num)]

lemma follower_F (pos : 0 ≤ δ) (small : δ ≤ 1/32)
    (lo : 1/3 ≤ x) (hi : x ≤ 1/3+1/12) :
    costF η δ x ≤ 1 + η^2*(1+11*δ^2) := by
  simp only [costF,via]
  linarith only [from_origin (η:=η),line_step (η:=η) lo,into_hub (η:=η) small hi,
    hub_to_goal (η:=η) pos]

lemma auxiliary (pos : 0 ≤ δ) (small : δ ≤ 1/32)
    (lo : 1/3 ≤ x) (hi : x ≤ 1/3+1/12) :
    costAux η δ x ≤ 1 + η^2*2 := by
  simp only [costAux,via]
  have h : 9*δ/8+7*δ^2 ≤ 1 := by nlinarith
  linarith only [from_origin (η:=η),line_step (η:=η) lo,into_hub (η:=η) small hi,
    from_hub (η:=η) pos,last_step (η:=η) (x:=2/3) (by norm_num),
    mul_le_mul_of_nonneg_left h (sq_nonneg η)]

end AtgCheck.Route
