import AtgCheck.ProbeTracks

/-! One finite threshold for every path of a given length. The total error includes the observed endpoint distance, fixed joins and angular measurement. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

variable {l : ℕ}

def hinge (M x : ℝ) := max (x-M) 0

lemma hinge_lipschitz (M x y : ℝ) : |hinge M x - hinge M y| ≤ |x-y| := by
  apply (abs_max_sub_max_le_max ..).trans
  simp

def jump (z : Fin (l+1) → Space k) (i : Fin l) := z i.succ - z i.castSucc

def Picture (M η : ℝ) (x : Fin l → Axis k → ℝ) (z : Fin (l+1) → Space k) :=
  ∀ i u, |hinge M (x i u) - max (component u (jump z i)) 0| ≤ η

/-- A reliable local test translates the endpoint threshold or
endpoint equality and every signed reading into one frame. -/
def Accurate (k l : ℕ) (M η δ : ℝ) :=
  ∀ {X : Type} (P : Track X k l) (p : Price ℚ X) (x : Fin l → Axis k → ℝ)
    (e : ℝ), e ≤ δ → P.Fits p M e x →
      ∃ z, Picture M η x z ∧ |P.separation p - dist (z 0) (z (Fin.last l))| + e ≤ η

theorem accuracy [NeZero k] [Laws] (short : ¬ Flat (k+1)) (l : ℕ) (pos : 0 < η) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ M, M₀ ≤ M → Accurate k l M η δ := by
  obtain ⟨M₀,m,δ,d,good⟩ :=
    common_coordinates (Fin (l+1)) short Track.width_pos (half_pos pos)
  refine ⟨M₀,m,min 1 (min δ (η/6)),by positivity,?_⟩
  intro M b X P p x e a h
  obtain ⟨one,v⟩ := le_min_iff.mp a
  obtain ⟨ed,w⟩ := le_min_iff.mp v
  obtain ⟨z,y⟩ := good M b e ed _ (h.columns (m.trans_le b) one)
  refine ⟨z,?_,?_⟩
  · intro i u
    apply (abs_max_sub_max_le_max ..).trans
    rw [max_le_iff,sub_self,abs_zero]
    have t := abs_le.mp (y.signed i.castSucc i.succ u)
    have r := abs_le.mp (h.near i u)
    unfold jump
    exact ⟨abs_le.mpr (by constructor <;> linarith),pos.le⟩
  have r := y.endpoints 0 (Fin.last l)
  rw [Track.pull_d] at r
  unfold Track.separation
  linarith

lemma telescope {E : Type} [AddCommGroup E] (z : Fin (l+1) → E) :
    (∑ i : Fin l, (z i.succ - z i.castSucc)) = z (Fin.last l) - z 0 := by
  rw [sum_sub_distrib]
  have a := Fin.sum_univ_succ z
  have b := Fin.sum_univ_castSucc z
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm,← a,b,add_comm])

lemma Picture.path {z : Fin (l+1) → Space k} {x : Fin l → Axis k → ℝ}
    (h : Picture M η x z) (pos : 0 ≤ η) (i : Fin l) :
    ‖jump z i‖ ≤ √(∑ u, hinge M (x i u)^2) + √(2*(k:ℝ))*η := by
  let a : EuclideanSpace ℝ (Axis k) := WithLp.toLp _ fun u => hinge M (x i u)
  let b : EuclideanSpace ℝ (Axis k) :=
    WithLp.toLp _ fun u => max (component u (jump z i)) 0
  have ea : ‖a‖ = √(∑ u, hinge M (x i u)^2) := by
    rw [← Real.sqrt_sq (norm_nonneg a),EuclideanSpace.norm_sq_eq]
    simp [a,Real.norm_eq_abs]
  have eb : ‖b‖ = ‖jump z i‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,← signed_squares]
    simp [b,Real.norm_eq_abs]
  have d : ‖a-b‖ ≤ √(2*(k:ℝ))*η := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.norm_sq_eq,mul_pow,Real.sq_sqrt (by positivity)]
    refine (sum_le_card_nsmul _ _ (η^2) ?_).trans ?_
    · intro u _
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i u) 2
    · simp [nsmul_eq_mul,Axis]
  have e := norm_sub_norm_le b a
  rw [norm_sub_rev] at e
  linarith


variable {l : ℕ} {x : Fin l → Axis k → ℝ}

def lengths (M : ℝ) (x : Fin l → Axis k → ℝ) :=
  ∑ i, √(∑ u, hinge M (x i u)^2)

lemma lengths_nonneg : 0 ≤ lengths M x :=
  sum_nonneg fun _ _ => Real.sqrt_nonneg _

lemma Accurate.data {X : Type} {P : Track X k l} {p : Price ℚ X}
    (r : Accurate k l M η δ) (pos : 0 ≤ η) (small : ε ≤ δ) (h : P.Fits p M ε x)
    (v : |P.separation p - d| ≤ ε) :
    d ≤ η + lengths M x + (l:ℝ) * (√(2*(k:ℝ))*η) := by
  obtain ⟨z,t,e⟩ := r P p x ε small h
  have b : dist (z 0) (z (Fin.last l)) ≤ lengths M x + (l:ℝ) * (√(2*(k:ℝ))*η) := by
    rw [dist_comm,dist_eq_norm,← telescope z]
    refine (norm_sum_le ..).trans ((sum_le_sum (s:=univ) (fun i _ => t.path pos i)).trans ?_)
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_rfl
  linarith [(abs_le.mp v).1,le_abs_self (P.separation p-dist (z 0) (z (Fin.last l)))]

lemma Picture.chain {z : Fin (l+1) → Space k} (h : Picture M η x z) (u : Axis k)
    (short : dist (z 0) (z (Fin.last l)) ≤ 1+η) {b : ℝ}
    (gap : 0 < b-η) (long : 1+η < (l:ℝ)*(b-η)) :
    ∃ i, hinge M (x i u) ≤ b := by
  by_contra! bad
  have piece (i : Fin l) : b-η ≤ component u (z i.succ) - component u (z i.castSucc) := by
    rw [← component_sub]
    have p := (abs_le.mp (h i u)).2
    unfold jump at p
    rcases max_choice (component u (z i.succ - z i.castSucc)) 0 with m|m <;>
      rw [m] at p <;> linarith [bad i]
  have eq := sum_le_sum (s:=univ) fun i _ => piece i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    telescope (fun i => component u (z i)),← component_sub] at eq
  rw [dist_comm,dist_eq_norm] at short
  exact long.not_ge (eq.trans ((le_abs_self _).trans ((component_le _ _).trans short)))

lemma Accurate.probe {X : Type} {P : Track X k l} {p : Price ℚ X}
    (r : Accurate k l M η δ) (small : ε ≤ δ) (h : P.Fits p M ε x)
    (v : P.separation p ≤ 1 + ε) (u : Axis k) (gap : 0 < b-η)
    (long : 1+η < (l:ℝ)*(b-η)) : ∃ i, hinge M (x i u) ≤ b := by
  obtain ⟨z,t,e⟩ := r P p x ε small h
  refine t.chain u ?_ gap long
  linarith [neg_le_abs (P.separation p - dist (z 0) (z (Fin.last l)))]

end AtgCheck.Probe
