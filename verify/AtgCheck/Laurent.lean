import AtgCheck.PowerSpan

/-! The limit rule in Section 16.1 for every complex system. Taking
powers before passing to a spanning subfamily incurs only a polynomial
number of summands. Consequently any pointwise convergent family works,
including Laurent families with poles canceled in the combined entries. -/
noncomputable section
namespace AtgCheck.Laurent
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology
open Filter Finset
variable {S X Y K I J : Type}

section Rates
variable [Field K] [Finite X] [Finite Y] (p : Rates K S)

lemma restriction {x y : Obj K S} (h : x.Res y) : p y ≤ p x := by
  obtain ⟨_,_,σ,_,_,q,e⟩ := p.big
  rw [← e,← e]
  exact q.res (h.base σ)

lemma nonnegative (x : Obj K S) : 0 ≤ p x := by
  obtain ⟨_,_,_,_,_,q,e⟩ := p.big
  rw [← e]
  exact q.nonneg _

lemma prices_mul (x y : Obj K S) : p (x*y) ≤ p x + p y := by
  obtain ⟨_,_,_,_,_,q,e⟩ := p.big
  rw [← e,← e,← e,map_mul]
  exact q.mul_le _ _

lemma powers (L : Layout S X) (t : X → K) (n : ℕ) :
    p (Raw.of (L.pow n) (tpow t n)).obj = n * p (Raw.of L t).obj := by
  obtain ⟨_,_,_,_,_,q,e⟩ := p.big
  change p ((Raw.of L t).power n).obj = _
  rw [Raw.power_obj,← e,← e,map_pow,q.pow]

lemma scaling (L : Layout S X) (t : X → K) (u : K) :
    p (Raw.of L (u • t)).obj ≤ p (Raw.of L t).obj := by
  apply restriction
  apply Obj.res_obj.mpr
  have h := Layout.res_mul t (L.pure_const u)
  rw [show (fun x => t x*u) = u • t from funext fun x => mul_comm _ _] at h
  exact h

end Rates

variable [Finite X]

theorem closed [Nonempty S] (p : Rates ℂ S) (L : Layout S X) {l : Filter I} [l.NeBot]
    {f : I → X → ℂ} {v : X → ℂ} {u : ℝ}
    (conv : Tendsto f l (𝓝 v)) (ev : ∀ᶠ i in l, f i ≠ 0 → p (Raw.of L (f i)).obj ≤ u)
    (live : v ≠ 0) : p (Raw.of L v).obj ≤ u := by
  let := Fintype.ofFinite X
  let : Finite L.supp := L.finite_supp.to_subtype
  let g := Sum.elim (fun _ : Unit => (Classical.ofNonempty : S)) (Subtype.val : L.supp → S)
  have supp : L.supp ⊆ Set.range g := fun x h => ⟨.inr ⟨x,h⟩,rfl⟩
  have wg : 0 ≤ p.width g := nonnegative p _
  let d := p (Raw.of L v).obj
  have per (n : ℕ) : n*d ≤ n*u + p.width g * bits (X → Fin (n+1)) := by
    obtain ⟨D,_,a,c,ok,size,eq⟩ := limits conv _ ev n
    have ne : tpow v n ≠ 0 := by
      apply (Raw.obj_ne (r:= (Raw.of L v).power n)).mp
      rw [Raw.power_obj]
      exact pow_ne_zero _ (Raw.obj_ne.mpr live)
    obtain ⟨i,hi,b⟩ := (rates_rules p).sum g (L.pow n) ((L.supp_pow n).trans supp)
      (fun i => c i • tpow (f (a i)) n) (eq.symm ▸ ne)
    rw [eq,powers] at b
    apply b.trans
    apply add_le_add
    · apply (scaling p _ _ _).trans
      rw [powers]
      by_cases hn : n = 0
      · simp [hn]
      have nz : f (a i) ≠ 0 := by
        intro h
        apply hi
        have e : tpow (f (a i)) n = 0 := by
          funext x
          simp [h,hn]
        rw [e,smul_zero]
      exact mul_le_mul_of_nonneg_left (ok i nz) (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_left _ wg
    rw [bits_eq,bits_eq]
    have : Nonempty D := ⟨i⟩
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast size)
  by_contra! bad
  have pos : 0 < d-u := sub_pos.mpr bad
  let r := (d-u)/(1+p.width g)
  have hr : 0<r := div_pos pos (by positivity)
  obtain ⟨n,hn,e⟩ := ((eventually_gt_atTop 0).and (eventually_bits_types X hr)).exists
  have h := (per n).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left e wg))
  have step : (1+p.width g)*r = d-u := mul_div_cancel₀ _ (by positivity)
  have npos : (0:ℝ)<n := Nat.cast_pos.mpr hn
  nlinarith only [h,congrArg (fun z : ℝ => (n:ℝ)*z) step,mul_pos npos hr]

def Bound (L : Layout Plane X) (v : X → ℂ) (u : ℝ) : Prop :=
  ∀ p : Rates ℂ Plane, p.d = dist → v ≠ 0 → p (Raw.of L v).obj ≤ u

theorem Bound.limit {L : Layout Plane X} {l : Filter I} [l.NeBot]
    {f : I → X → ℂ} {v : X → ℂ} {u : ℝ}
    (conv : Tendsto f l (𝓝 v)) (ev : ∀ᶠ i in l, Bound L (f i) u) : Bound L v u :=
  fun p hp => closed p L conv (ev.mono fun _ h => h p hp)

/-- Ordered degeneration. Controller first, followers next. The two
one-variable limits need not be interchangeable. -/
theorem ordered {L : Layout Plane X} {w : ℂ → ℂ → X → ℂ} {g : ℂ → X → ℂ}
    {v : X → ℂ} {u : ℝ}
    (valid : ∀ x y, x ≠ 0 → y ≠ 0 → Bound L (w x y) u)
    (inner : ∀ x, x ≠ 0 → Tendsto (w x) (𝓝[≠] 0) (𝓝 (g x)))
    (outer : Tendsto g (𝓝[≠] 0) (𝓝 v)) : Bound L v u := by
  apply Bound.limit outer
  filter_upwards [self_mem_nhdsWithin] with x hx
  apply Bound.limit (inner x hx)
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact valid _ _ hx hy

end AtgCheck.Laurent
