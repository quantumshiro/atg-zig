import AtgCheck.RouteGraph

/-! Continuous tracks underlying Figure 5. A point inserted at any
monotone sequence of cut or output times incurs no additional price.
The auxiliary track through R is distinct from both follower tracks. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
variable {u v t r h f g m : ℝ}
namespace Track

def Priced (p : Track) (η t : ℝ) := ∃ c ≤ t, p.Covers η 0 0 1 0 c

lemma Priced.mono {p : Track} (h : p.Priced η t) (e : t ≤ r) : p.Priced η r :=
  let ⟨c,l,ok⟩ := h; ⟨c,l.trans e,ok⟩

def direct (η : ℝ) := straight η 0 0
def down (η : ℝ) := straight η 1 (-1)
def steep (η : ℝ) := straight η 0 2
def shallow (η : ℝ) := straight η 0 (1/2)
def viaA (η : ℝ) := (steep η).link (down η) (1/3)
def viaB (η : ℝ) := (shallow η).link (down η) (2/3)
def toT (η δ : ℝ) := connect η (2/3-δ) ((2/3-δ)/2) 1 0
def viaD (η δ : ℝ) := (shallow η).link (toT η δ) (2/3-δ)
def toR (η δ x : ℝ) :=
  (viaA η).link (connect η x (1-x) (2/3-δ) ((2/3-δ)/2)) x
def viaF (η δ x : ℝ) := (toR η δ x).link (toT η δ) (2/3-δ)
def viaAux (η δ x : ℝ) := (toR η δ x).link (viaB η) (2/3-δ)

lemma straightA : (steep η).Covers η 0 0 (1/3) (1-1/3) (dist origin (line η (1/3))) := by
  rw [← left (η:=η)]
  exact linear (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma straightB (a0 : 0 ≤ a) (ab : a ≤ b) (b1 : b ≤ 1) :
    (shallow η).Covers η a (a/2) b (b/2) (dist (rise η a) (rise η b)) := by
  exact linear ab (by ring) (by ring) (by linarith) (by linarith) (by linarith) (by linarith)

lemma uphill (a0 : 0 ≤ a) (a1 : a ≤ 1) :
    (shallow η).Covers η 0 0 a (a/2) (dist origin (rise η a)) := by
  have h := straightB (η:=η) le_rfl a0 a1
  rw [show rise η 0 = origin by simp [rise,left],zero_div] at h
  exact h

lemma downhill (a0 : 0 ≤ a) (ab : a ≤ b) (b1 : b ≤ 1) :
    (down η).Covers η a (1-a) b (1-b) (dist (line η a) (line η b)) := by
  exact linear ab (by ring) (by ring) (by linarith) (by linarith) (by linarith) (by linarith)

lemma end_line (a0 : 0 ≤ a) (a1 : a ≤ 1) :
    (down η).Covers η a (1-a) 1 0 (dist (line η a) goal) := by
  have h := downhill (η:=η) a0 a1 le_rfl
  rw [show line η 1 = goal by simp [line,right],sub_self] at h
  exact h

lemma main_A (lo : 1/3 ≤ x) (hi : x ≤ 1) :
    (viaA η).Covers η 0 0 x (1-x)
      (dist origin (line η (1/3)) + dist (line η (1/3)) (line η x)) :=
  straightA.join (downhill (by norm_num) lo hi)

lemma main_B (lo : 0 ≤ x) (hi : x ≤ 2/3) :
    (viaB η).Covers η x (x/2) 1 0
      (dist (rise η x) (line η (2/3)) + dist (line η (2/3)) goal) := by
  have h := straightB (η:=η) lo hi (by norm_num)
  rw [elbow,show (2/3:ℝ)/2 = 1-2/3 by norm_num] at h
  exact h.join (end_line (by norm_num) (by norm_num))

lemma tail_D (small : 0 ≤ δ) (range : δ ≤ 1/32) :
    (toT η δ).Covers η (2/3-δ) ((2/3-δ)/2) 1 0 (dist (hub η δ) goal) := by
  rw [← right (η:=η)]
  exact segment (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)

lemma middle (small : 0 ≤ δ) (range : δ ≤ 1/32) (lo : 1/3 ≤ x) (hi : x ≤ 1/3+1/12) :
    (toR η δ x).Covers η 0 0 (2/3-δ) ((2/3-δ)/2)
      (dist origin (line η (1/3)) + dist (line η (1/3)) (line η x) +
        dist (line η x) (hub η δ)) :=
  (main_A lo (by linarith)).join
    (segment (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))

lemma charge_direct : (direct η).Priced η 1 := by
  refine ⟨dist (pt η 0 0) (pt η 1 0),by rw [left,right,chord],?_⟩
  exact linear (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma charge_B : (viaB η).Priced η (costB η) := by
  have h := main_B (η:=η) (x:=0) (by norm_num) (by norm_num)
  rw [show rise η 0 = origin by simp [rise,left],zero_div] at h
  exact ⟨_,le_rfl,h⟩

lemma charge_C : (viaB η).Priced η (costC η δ) :=
  charge_B.mono (by
    simp only [costB,costC,via]
    linarith only [dist_triangle origin (hub η δ) (line η (2/3))])

lemma charge_D (small : 0 ≤ δ) (range : δ ≤ 1/32) :
    (viaD η δ).Priced η (costD η δ) :=
  ⟨_,le_rfl,(uphill (by linarith) (by linarith)).join (tail_D small range)⟩

lemma charge_E : (viaA η).Priced η (costE η) := by
  have h := (straightA (η:=η)).join (end_line (by norm_num) (by norm_num))
  refine ⟨_,?_,h⟩
  simp only [costE,via]
  exact add_le_add le_rfl (dist_triangle ..)

lemma charge_F (small : 0 ≤ δ) (range : δ ≤ 1/32) (lo : 1/3 ≤ x) (hi : x ≤ 1/3+1/12) :
    (viaF η δ x).Priced η (costF η δ x) := by
  refine ⟨_,?_,(middle small range lo hi).join (tail_D small range)⟩
  simp only [costF,via,add_assoc]
  exact le_rfl

lemma charge_Aux (small : 0 ≤ δ) (range : δ ≤ 1/32) (lo : 1/3 ≤ x) (hi : x ≤ 1/3+1/12) :
    (viaAux η δ x).Priced η (costAux η δ x) := by
  refine ⟨_,?_,(middle small range lo hi).join (main_B (by linarith) (by linarith))⟩
  simp only [costAux,via,hub,add_assoc]
  exact le_rfl

end Track
end AtgCheck.Route
