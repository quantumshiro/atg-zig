import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic

/-! A flat trapezoid in a CAT(0) space. Equality at one interior
parameter forces equality on adjacent sides. This includes coincident
parallel edges. -/
noncomputable section
namespace AtgCheck.Box
open OAI.NumberTheory.Transcendence.Schanuel.CAT Filter
open scoped unitInterval Topology
variable {X : Type*} [MetricSpace X] [Space X]

def Exact (a b c : X) (r : I) : Prop :=
  dist a (chord b c r)^2 =
    (1 - (r:ℝ)) * dist a b ^ 2 + r * dist a c ^ 2 - (1 - (r:ℝ)) * r * dist b c ^ 2

lemma earlier (a b c : X) (r s : I) (hr : (r:ℝ) < 1) (hs : s ≤ r)
    (eq : Exact a b c r) : Exact a b c s := by
  have sr : (s:ℝ) ≤ (r:ℝ) := hs
  have pos : 0 < 1 - (s:ℝ) := by linarith
  let t : I := ⟨((r:ℝ)-s)/(1-s),unitInterval.div_mem (by linarith) pos.le (by linarith)⟩
  have ht : (t:ℝ) < 1 := (div_lt_one pos).mpr (by linarith)
  have h : Set.Icc.convexComb s 1 t = r := by
    ext
    rw [Set.Icc.coe_convexComb,show ((1:I):ℝ) = 1 from rfl]
    dsimp [t]
    field_simp
    ring
  have e := congrArg (chord b c) h
  rw [chord_convexComb,chord_one] at e
  have p := cn (chord b c s) c t a
  rw [e,eq,dist_chord_right] at p
  have rat := congrArg Subtype.val h
  rw [Set.Icc.coe_convexComb,show ((1:I):ℝ) = 1 from rfl] at rat
  rw [← rat] at p
  refine le_antisymm (cn _ _ _ _) ?_
  apply le_of_mul_le_mul_left _ (show 0 < 1-(t:ℝ) by linarith)
  linear_combination p

private lemma square_step {t u v w : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : 0 ≤ u) (h : u ≤ (1-t)*v + w) :
    t*u^2 ≤ t*(1-t)*v^2+w^2 := by
  have s := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu h 2) ht
  linear_combination s + (1-t) * sq_nonneg (t*v-w)

/-- If the CAT bound is sharp on the base of a triangle at any interior
point, it is sharp at every point on an adjacent side. -/
lemma rotate (a b c : X) (r : I) (hr : 0 < (r:ℝ)) (hr' : (r:ℝ) < 1)
    (eq : Exact a b c r) (t : I) : Exact c b a t := by
  let x := chord b a t
  have lim : Tendsto (fun s : ℝ =>
      t * dist a c^2 + (1-(t:ℝ))*(1-s)*dist b c^2 - t*(1-(t:ℝ))*dist b a^2)
      (𝓝[>] 0) (𝓝 (t * dist a c^2 + (1-(t:ℝ))*(1-0)*dist b c^2 -
        t*(1-(t:ℝ))*dist b a^2)) :=
    (show Continuous (fun s : ℝ => t * dist a c^2 + (1-(t:ℝ))*(1-s)*dist b c^2 -
      t*(1-(t:ℝ))*dist b a^2) by fun_prop).continuousWithinAt
  refine le_antisymm (cn _ _ _ _) ?_
  rw [dist_comm c b,dist_comm c a,dist_comm c (chord _ _ _),add_comm]
  rw [sub_zero,mul_one,mul_comm (t:ℝ) (1-t)] at lim
  refine le_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hr)] with s hs sr
  let u : I := ⟨s,(show 0 < s from hs).le,sr.le.trans hr'.le⟩
  have p := dist_triangle a x (chord b c u)
  rw [dist_comm a x,show dist x a = _ from dist_chord_right b a t] at p
  have q := square_step t.property.1 t.property.2 dist_nonneg p
  rw [earlier a b c r u hr' sr.le eq,dist_comm a b] at q
  have w := cn b c u x
  rw [show dist x b = _ from dist_chord_left b a t] at w
  change _ ≤ dist x c ^ 2
  apply le_of_mul_le_mul_left _ (show 0 < s from hs)
  dsimp [u] at q w
  linear_combination q + w


/-- The top edge has length q times the bottom one, with right endpoints
aligned. The crossing diagonals have the same interpolation parameter. -/
lemma trapezoid (a b c d : X) (L H q : ℝ) (hq : 0 < q)
    (ab : dist a b ^ 2 = L) (ac : dist a c ^ 2 = (1-q)^2*L + H)
    (ad : dist a d ^ 2 = L + H) (bc : dist b c ^ 2 = q^2*L + H)
    (bd : dist b d ^ 2 = H) (cd : dist c d ^ 2 = q^2*L) (t : I) :
    dist c (chord a b t) ^ 2 = ((t:ℝ) - (1-q)) ^ 2*L + H := by
  let r : I := ⟨1 / (1+q),by positivity,
    (div_le_one (by linarith : (0:ℝ) < 1+q)).mpr (by linarith)⟩
  have hr : 0 < (r:ℝ) := by dsimp [r]; positivity
  have hr' : (r:ℝ) < 1 := (div_lt_one (by linarith : (0:ℝ) < 1+q)).mpr (by linarith)
  have hit : 1 - (r:ℝ) - q*r = 0 := by dsimp [r]; field_simp; ring
  have sharp : Exact a b c r := by
    let e := chord b c r
    have h := (sq_nonneg _).trans (cn a d r e)
    rw [dist_comm e a,dist_comm e d,ad] at h
    have g := cn b c r d
    rw [dist_comm d b,dist_comm d c,bd,cd,bc] at g
    refine le_antisymm (cn _ _ _ _) ?_
    rw [ab,ac,bc]
    change _ ≤ dist a e ^ 2
    apply le_of_mul_le_mul_left _ (show 0 < 1-(r:ℝ) by linarith)
    have z : (1 - (r:ℝ) - q*r)^2 * L = 0 := by rw [hit]; ring
    dsimp [e] at *
    linear_combination h + (r:ℝ) * g + z
  have z := rotate a b c r hr hr' sharp (σ t)
  unfold Exact at z
  rw [chord_symm,unitInterval.coe_symm_eq,dist_comm c b,dist_comm c a,dist_comm b a,
      bc,ac,ab] at z
  exact z.trans (by ring)

/-- Constant-speed interpolation along opposite sides of a rectangle. -/
theorem rectangle (a b c d : X) (L H : ℝ)
    (ab : dist a b ^ 2 = L) (ac : dist a c ^ 2 = H)
    (ad : dist a d ^ 2 = L + H) (bc : dist b c ^ 2 = L + H)
    (bd : dist b d ^ 2 = H) (cd : dist c d ^ 2 = L) (t u : I) :
    dist (chord a b t) (chord c d u) ^ 2 = ((t:ℝ) - u)^2*L + H := by
  have left (v : I) : dist c (chord a b v)^2 = (v:ℝ)^2*L + H := by
    simpa using trapezoid a b c d L H 1 one_pos ab (by simpa) ad (by simpa) bd (by simpa) v
  have right (v : I) : dist d (chord a b v)^2 = (1-(v:ℝ))^2*L + H := by
    have z := trapezoid b a d c L H 1 one_pos (by rwa [dist_comm]) (by simpa)
      bc (by simpa) ac (by simpa [dist_comm d c]) (σ v)
    simpa [unitInterval.coe_symm_eq] using z
  rcases t.property.2.eq_or_lt with e|e
  · have eq : t = 1 := Subtype.ext e
    rw [eq,chord_one]
    have z := trapezoid d c b a L H 1 one_pos (by rwa [dist_comm])
      (by simpa [dist_comm d b]) (by rwa [dist_comm]) (by simpa [dist_comm c b])
      (by rwa [dist_comm]) (by simpa [dist_comm b a]) (σ u)
    simpa [unitInterval.coe_symm_eq] using z
  have z := trapezoid c d (chord a b t) b L H (1-t) (by linarith) cd
    (by simpa using left t) (by rwa [dist_comm]) (right t) (by rwa [dist_comm])
    (by rw [dist_chord_right,mul_pow,ab]) u
  rw [sub_sub_cancel, sub_sq_comm] at z
  exact z

end AtgCheck.Box
