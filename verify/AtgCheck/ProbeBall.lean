import AtgCheck.ProbeFrame

/-! The discrepancies are minima over the complete modular spectral metric cone, including scale zero. The connectivity proof allows any finite path tree, repeated tests and singleton balls. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

variable {D E : Type}

def Adjacent (link : E → X × X) (u v : X) := ∃ e, link e = (u,v) ∨ link e = (v,u)

structure Ball (X D E : Type) where
  pair : D → X × X
  link : E → X × X
  length : E → ℝ
  nonneg : ∀ i, 0 ≤ length i
  connected : ∀ u v, Relation.ReflTransGen (Adjacent link) u v

namespace Ball
variable (B : Ball X D E)

def span (p : Price ℚ X) (r : X × X) := p.d r.1 r.2

structure Pass (x : D → ℝ) (p : Price ℚ X) (ε : ℝ) : Prop where
  slack : 0 ≤ ε
  equality : ∀ i, |span p (B.pair i) - x i| ≤ ε
  cap : ∀ i, span p (B.link i) ≤ B.length i + ε

def levels (x : D → ℝ) := {ε | ∃ p, B.Pass x p ε}

def discrepancy (x : D → ℝ) := sInf (B.levels x)

lemma lower (x : D → ℝ) : 0 ∈ lowerBounds (B.levels x) :=
  fun _ e => e.choose_spec.slack

lemma test_le {x : D → ℝ} {p : Price ℚ X} (h : B.Pass x p ε) : B.discrepancy x ≤ ε :=
  csInf_le ⟨0,B.lower x⟩ ⟨p,h⟩

lemma closed (x : D → ℝ) : IsClosed {z : Price ℚ X × ℝ | B.Pass x z.1 z.2} := by
  have e : {z : Price ℚ X × ℝ | B.Pass x z.1 z.2} =
      {z | 0 ≤ z.2} ∩
      (⋂ i, {z | |span z.1 (B.pair i)-x i| ≤ z.2}) ∩
      (⋂ i, {z | span z.1 (B.link i) ≤ B.length i + z.2}) := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
    exact ⟨fun h => ⟨⟨h.slack,h.equality⟩,h.cap⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  rw [e]
  exact ((isClosed_le continuous_const continuous_snd).inter (isClosed_iInter fun i =>
    isClosed_le (((Price.continuous_d ..).comp continuous_fst).sub continuous_const).abs
      continuous_snd)).inter (isClosed_iInter fun i =>
        isClosed_le ((Price.continuous_d ..).comp continuous_fst)
          (continuous_const.add continuous_snd))

variable [Laws]
lemma bound (x : D → ℝ) (T : ℝ) (u v : X) :
    ∃ M, ∀ p ε, B.Pass x p ε → ε ≤ T → p.d u v ≤ M := by
  induction B.connected u v with
  | refl => exact ⟨0,fun p _ _ _ => (d_self p u).le⟩
  | @tail v w _ edge ih =>
    obtain ⟨i,hi⟩ := edge
    obtain ⟨m,hm⟩ := ih
    refine ⟨m+(B.length i+T),fun p ε h t => ?_⟩
    apply (d_tri p u v w).trans
    apply add_le_add (hm p ε h t)
    have cap := (h.cap i).trans (add_le_add le_rfl t)
    rcases hi with hi|hi <;> rw [hi] at cap
    · exact cap
    · rw [d_comm]
      exact cap

lemma zero {x : D → ℝ} (h : 0 ≤ ε) (cap : ∀ i, |x i| ≤ ε) : ε ∈ B.levels x := by
  obtain ⟨q,_⟩ := Laws.plane ℚ
  refine ⟨q.pull (fun _ => 0),h,fun i => ?_,fun i => ?_⟩
  · simpa [span,Price.d_pull,d_self] using cap i
  · simp only [span,Price.d_pull,d_self]
    exact add_nonneg (B.nonneg _) h

variable [Finite D]
lemma feasible (x : D → ℝ) : (B.levels x).Nonempty := by
  obtain ⟨M,h⟩ := (Set.finite_range (fun i => |x i|)).bddAbove
  exact ⟨max 0 M,B.zero (le_max_left ..)
    (fun i => (h (Set.mem_range_self i)).trans (le_max_right ..))⟩

lemma nonnegative (x : D → ℝ) : 0 ≤ B.discrepancy x :=
  le_csInf (B.feasible x) (B.lower x)

theorem attained (x : D → ℝ) : ∃ p, B.Pass x p (B.discrepancy x) := by
  obtain ⟨T,q,h⟩ := B.feasible x
  choose M hm using B.bound x T
  have compact := ((Laws.compact (K:=ℚ) M).prod (isCompact_Icc (a:=0) (b:=T))).inter_right
    (B.closed x)
  obtain ⟨⟨p,e⟩,⟨⟨_,_,upper⟩,pass⟩,minimal⟩ :=
    compact.exists_isMinOn ⟨(q,T),⟨fun i j => hm i j q T h le_rfl,h.slack,le_rfl⟩,h⟩
      continuous_snd.continuousOn
  have eq : B.discrepancy x = e := by
    refine (B.test_le pass).antisymm (le_csInf (B.feasible x) ?_)
    rintro a ⟨r,k⟩
    rcases le_total a T with b|b
    · exact minimal (a:=(r,a)) ⟨⟨fun i j => hm i j r a k b,k.slack,b⟩,k⟩
    · exact upper.trans b
  exact ⟨p,eq.symm ▸ pass⟩


omit [Laws] [Finite D] in
lemma perturb {p : Price ℚ X} {x y : D → ℝ} (h : B.Pass x p ε)
    (e : 0 ≤ η) (close : ∀ i, |y i - x i| ≤ η) : B.Pass y p (ε+η) := by
  refine ⟨add_nonneg h.slack e,fun i => ?_,fun i => (h.cap i).trans (by linarith)⟩
  exact (abs_sub_le _ (x i) _).trans (add_le_add (h.equality i)
    ((abs_sub_comm ..).trans_le (close i)))

theorem variation {x y : D → ℝ} (e : 0 ≤ η) (close : ∀ i, |x i-y i| ≤ η) :
    |B.discrepancy x-B.discrepancy y| ≤ η := by
  obtain ⟨p,a⟩ := B.attained x
  obtain ⟨q,b⟩ := B.attained y
  rw [abs_le]
  constructor
  · linarith [B.test_le (B.perturb (y:=y) a e
      (fun i => (abs_sub_comm ..).trans_le (close i)))]
  · linarith [B.test_le (B.perturb b e close)]

omit [Finite D] in
theorem advice [Fintype D] {A : Set (D → ℝ)} (compact : IsCompact A) (pos : 0 < η) :
    ∃ t : Finset (Price ℚ X), ∀ x ∈ A, ∃ p ∈ t, B.Pass x p (B.discrepancy x + η) := by
  obtain ⟨s,_,finite,h⟩ := compact.finite_cover_balls (half_pos pos)
  choose p good using B.attained
  refine ⟨finite.toFinset.image p,fun x hx => ?_⟩
  obtain ⟨y,h₁,h₂⟩ := Set.mem_iUnion₂.mp (h hx)
  have close (i : D) : |x i - y i| ≤ η/2 := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist x y i).trans (Metric.mem_ball.mp h₂).le
  refine ⟨p y,mem_image_of_mem _ (finite.mem_toFinset.mpr h₁),?_⟩
  have e := B.perturb (good y) (half_pos pos).le close
  have v := (abs_le.mp (B.variation (half_pos pos).le close)).1
  exact ⟨add_nonneg (B.nonnegative _) pos.le,
    fun i => (e.equality i).trans (by linarith),fun i => (e.cap i).trans (by linarith)⟩

end Ball

end AtgCheck.Probe
