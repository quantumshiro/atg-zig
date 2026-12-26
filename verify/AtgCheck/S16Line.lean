import AtgCheck.ModularLaws
import OAI.NumberTheory.Transcendence.TensorRate.Convexity

/-! The line for Corollary 16.9 without the existence theorem for
higher dimensional flats. A segment in the CAT(0) hull of two sites
realizes each finite set, and compactness glues those realizations. -/
noncomputable section
namespace AtgCheck.Transfer.LineLaw
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical
variable {K : Type} [Field K]

theorem pair (K : Type) [Field K] : ∃ p : Price K Bool, p.d false true = 1 := by
  obtain ⟨φ,m⟩ := MenuPoint.exists_modular K Bool
  obtain ⟨p,w,_⟩ := (MenuPoint.laws.normalized φ).mp m
  refine ⟨p,?_⟩
  rw [Price.d,Raw.edge_label,show (fun i : Bool => if i then true else false) = id by
    ext i; cases i <;> rfl]
  exact w

lemma segment {T : Type} [MetricSpace T] [CAT.Space T]
    (p : Price K T) (d : p.d = dist) (a b : T) (unit : dist a b = 1)
    (s : Finset ℝ) [Nonempty s] :
    ∃ q : Price K ℝ, ∀ x ∈ s, ∀ y ∈ s, q.d x y = dist x y := by
  have ne : s.Nonempty := Finset.nonempty_coe_sort.mp inferInstance
  let z := s.min' ne
  let r := s.max' ne - z + 1
  have h : z ≤ s.max' ne := Finset.min'_le _ _ (Finset.max'_mem _ _)
  have pos : 0 < r := by unfold r;linarith
  have atSite (x : ℝ) (hx : x ∈ s) : (x-z)/r ∈ Set.Icc (0:ℝ) 1 := by
    have lo : z ≤ x := Finset.min'_le _ _ hx
    have hi : x ≤ s.max' ne := Finset.le_max' _ _ hx
    refine ⟨div_nonneg (by linarith) pos.le,(div_le_iff₀ pos).mpr ?_⟩
    unfold r
    linarith
  let f (x : ℝ) := if h : x ∈ s then CAT.chord a b ⟨(x-z)/r,atSite x h⟩ else a
  refine ⟨(p.pull f).scale r pos.le,?_⟩
  intro x hx y hy
  simp only [Price.d_scale,Price.d_pull,d,f,dif_pos hx,dif_pos hy,CAT.dist_chord_time,
    unit,mul_one,Subtype.dist_eq,Real.dist_eq,←sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos pos]
  field_simp

theorem exists_line (K : Type) [Field K] :
    ∃ p : Price K ℝ, p.d = dist ∧ IsModRates p := by
  obtain ⟨p,h⟩ := pair K
  obtain ⟨T,metric,_,space,q,f,d,pull⟩ := PriceHull.of_prerequisites.hull p
  rw [←pull,Price.d_pull,d] at h
  obtain ⟨r,e,_⟩ := glue (K:=K) dist (fun _ : Finset ℝ => Set.univ)
    (fun _ => isClosed_univ) antitone_const
    (fun s _ => by
      obtain ⟨r,c⟩ := segment q d _ _ h s
      exact ⟨r,Set.mem_univ _,c⟩)
  exact ⟨r,e,(MenuPoint.laws.system r).mp r.spec⟩

end AtgCheck.Transfer.LineLaw
