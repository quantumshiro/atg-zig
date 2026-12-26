import AtgCheck.ProbeExtend
import AtgCheck.ProbeFrame

/-! A maximal modular flat admits no parallel copy at positive distance. First fill the intervening directions using CAT convexity, then align every chart to a common origin. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

variable [Laws]

structure Radial (p : Price ℚ (C × Ray k)) (H : ℝ) : Prop where
  cap (j : C) (x y : Ray k) : p.d (j,x) (j,y) ≤ dist x.loc y.loc
  hit (j : C) (i : Fin k) (r : ℝ) (hr : 0 ≤ r) :
    2*r ≤ p.d (j,⟨(true,i),r,hr⟩) (j,⟨(false,i),r,hr⟩)
  width (j l : C) (x : Ray k) : p.d (j,x) (l,x) ≤ H

structure Atlas (p : Price ℚ (C × Space k)) (H : ℝ) : Prop where
  iso (j : C) (x y : Space k) : p.d (j,x) (j,y) = dist x y
  width (j l : C) (x : Space k) : p.d (j,x) (l,x) ≤ H

lemma extend_width {p : Price ℚ (C × Space k)}
    (iso : ∀ j x y, p.d (j,x) (j,y) = dist x y) (j l : C)
    (rays : ∀ u : Ray k, p.d (j,u.loc) (l,u.loc) ≤ H) [NeZero k] (x : Space k) :
    p.d (j,x) (l,x) ≤ H := by
  let B (v : Space k) := ∀ t : ℝ, p.d (j,t • v) (l,t • v) ≤ H
  have basis (i : Fin k) : B (unit i) := by
    intro t
    rcases le_total 0 t with h|h
    · exact rays ⟨(false,i),t,h⟩
    · simpa [Ray.loc,dir] using rays ⟨(true,i),-t,neg_nonneg.mpr h⟩
  have zero : B 0 := by
    intro t
    simpa using rays (origin k)
  have addition (a b : Space k) (ha : B a) (hb : B b) : B (a+b) := by
    intro t
    let u := (2*t) • a
    let v := (2*t) • b
    have w : AffineMap.lineMap u v (1/2:ℝ) = t • (a+b) := by
      rw [AffineMap.lineMap_apply_module]
      unfold u v
      module
    have e : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
    have m (i : C) : Between p.d (i,u) (i,v) (i,t • (a+b)) (1/2) := by
      rw [← w]
      exact priced_between (f:=Prod.mk i) (iso i) u v e
    have hu : p.d (j,u) (l,u) ≤ H := ha _
    have hv : p.d (j,v) (l,v) ≤ H := hb _
    linarith [(wl p).convex _ _ _ _ _ _ _ e (m j) (m l)]
  have b : B x := by
    rw [← (EuclideanSpace.basisFun _ ℝ).sum_repr x]
    refine sum_induction _ B addition zero ?_
    intro i _ t
    rw [smul_smul]
    simpa only [EuclideanSpace.basisFun_apply,unit] using
      basis i (t * ((EuclideanSpace.basisFun _ ℝ).repr x i))
  simpa using b 1

lemma Radial.fill [Fintype C] [Nonempty C] [NeZero k] {p : Price ℚ (C × Ray k)}
    (r : Radial p H) :
    ∃ q : Price ℚ (C × Space k), Atlas q H ∧
      ∀ j l x y, q.d (j,x.loc) (l,y.loc) = p.d (j,x) (l,y) := by
  obtain ⟨q,eq,c⟩ := Extend.simultaneous p (origin k) Ray.loc r.cap
  have iso (j : C) (x y : Space k) : q.d (j,x) (j,y) = dist x y := by
    have cap : Contract (q.pull (Prod.mk j)) := by
      intro x y
      rw [Price.d_pull]
      exact c j x y
    rw [← Price.d_pull q (Prod.mk j) x y]
    apply congrFun₂ (cap.fill _)
    intro i
    apply cap.exact
    intro t h
    rw [Price.d_pull,norm_unit,mul_one]
    simpa [Ray.loc,dir] using
      (r.hit j i t h).trans_eq (eq j j ⟨(true,i),t,h⟩ ⟨(false,i),t,h⟩).symm
  exact ⟨q,⟨iso,fun j l => extend_width iso j l
    (fun u => (eq j l u u).trans_le (r.width j l u))⟩,eq⟩


lemma Atlas.align {p : Price ℚ (C × Space k)} (a : Atlas p H) (pos : 0 < H)
    (short : ¬ Flat (k+1)) (j l : C) :
    ∃ z, ∀ x, p.d (j,x) (l,z+x) = 0 := by
  let q := p.scale H⁻¹ (by positivity)
  let f (i : C) (x : Space k) := (i,H • x)
  have exacts (i : C) (x y : Space k) : q.d (f i x) (f i y) = dist x y := by
    simp only [q,f,Price.d_scale,a.iso,dist_smul₀,Real.norm_of_nonneg pos.le]
    field_simp
  have strip : Strip q (f j) (f l) := by
    refine ⟨exacts j,exacts l,fun x => ?_⟩
    rw [show q = _ from rfl, Price.d_scale]
    exact (inv_mul_le_iff₀ pos).mpr (by rw [mul_one];exact a.width j l _)
  obtain ⟨o,e⟩ := strip.displacement short
  refine ⟨H • o,fun x => ?_⟩
  have zero := strip.drift_eq 0 o (H⁻¹ • x)
  rw [zero_add,e,dist_self] at zero
  simp only [q,f,Price.d_scale,smul_add,smul_inv_smul₀ pos.ne'] at zero
  exact (mul_eq_zero.mp zero).resolve_left (inv_ne_zero pos.ne')

theorem Radial.coordinates [Fintype C] [Nonempty C] [NeZero k]
    {p : Price ℚ (C × Ray k)} (r : Radial p H) (pos : 0 < H) (short : ¬ Flat (k+1)) :
    ∃ z : C → Space k, ∀ j l x y, p.d (j,x) (l,y) = dist (z j+x.loc) (z l+y.loc) := by
  obtain ⟨q,a,e⟩ := r.fill
  let root : C := Classical.ofNonempty
  choose z h using fun j => a.align pos short j root
  refine ⟨z,fun j l x y => ?_⟩
  rw [← e, ← a.iso root]
  let rj := (root,z j+x.loc)
  let rl := (root,z l+y.loc)
  have e₁ : q.d (j,x.loc) rj = 0 := h _ _
  have e₂ : q.d (l,y.loc) rl = 0 := h _ _
  exact le_antisymm ((d_rect _ _ rj rl _).trans (by rw [e₁,d_comm q rl,e₂,zero_add,add_zero]))
    ((d_rect _ _ (j,x.loc) (l,y.loc) _).trans (by rw [d_comm q rj,e₁,e₂,zero_add,add_zero]))

end AtgCheck.Probe
