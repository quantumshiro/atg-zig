import AtgCheck.AppPanels

/-! Compare one stage increment with the increments on two families
of independent lines. Their scalar support gains agree pointwise. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable {A B C D : Family K R E} {s t : Finset (Pos E)}

open scoped RealInnerProductSpace
open MeasureTheory
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [Fintype I] {b : I → Pos E} {Q : Finset (Pos E)} {S T : Finset I}
  {F : Finset (Finset I)}

variable [Fintype R]

def pool (v : Columns K I R) (b : I → Pos E) (Q : Finset (Pos E)) (F : Finset (Finset I)) :=
  lines v (fun i => region b Q F {i})

omit [InnerProductSpace ℝ E] [Field K] in
lemma pool_last (v : Columns K I R) (b : I → Pos E) (Q : Finset (Pos E)) :
    pool v b Q (allStages I) = spread (offers v b) Q := by
  ext q
  rw [pool,mem_lines]
  simp only [region_last,mem_image]
  constructor
  · rintro ⟨i,⟨x,hx,e⟩,g⟩
    exact mem_image₂.mpr ⟨_,offered v b i,x,hx,Prod.ext g ((add_comm ..).trans e)⟩
  intro h
  obtain ⟨q,hq,x,hx,rfl⟩ := mem_image₂.mp h
  obtain ⟨i,_,rfl⟩ := mem_image.mp hq
  exact ⟨i,⟨x,hx,add_comm ..⟩,rfl⟩

variable [LinearOrder I] {v : Columns K I R}

omit [InnerProductSpace ℝ E] [Field K] in
lemma pool_add (v : Columns K I R) (b : I → Pos E) (Q : Finset (Pos E)) (F : Finset (Finset I))
    (S : Finset I) :
    pool v b Q (insert S F) = pool v b Q F ∪ supply v S (cap b Q S) := by
  unfold pool
  rw [add_lines]
  exact congrArg (lines v) (funext (region_step b Q F S))

lemma pool_full (hv : spans v) (g : Switches b (edges I) Q) (h : Stage F) :
    full (pool v b Q F) :=
  lines_full hv (fun i => region_ne h g {i})

variable [LinearOrder R]

omit [InnerProductSpace ℝ E] [LinearOrder I] in
lemma pool_above (hv : spans v) (u : Module.Basis R K (R → K)) (T : Finset R)
    (h : Stage F) (eq : space v S = space u T) :
    ∀ q ∈ panel u T (cap b Q univ) (region b Q F S),
      q.1 ∈ available (pool v b Q F) q.2 := by
  intro q hq
  obtain ⟨r,hr,e⟩ := mem_lines.mp hq
  rw [← e]
  by_cases t : r ∈ T
  · rw [if_pos t] at hr
    have l : space v S ≤ available (pool v b Q F) q.2 := by
      apply available_space
      intro i hi
      exact mem_lines.mpr ⟨i,wider (singleton_subset_iff.mpr hi) hr,rfl⟩
    rw [eq] at l
    exact l (Submodule.subset_span ⟨r,t,rfl⟩)
  rw [if_neg t] at hr
  exact available_all hv (fun i => mem_lines.mpr ⟨i,region_root h hr,rfl⟩) _

omit [InnerProductSpace ℝ E] [LinearOrder I] in
lemma pool_below (u : Module.Basis R K (R → K)) (T : Finset R) :
    ∀ q ∈ pool v b Q F, q.1 ∈ available (panel u T (region b Q F ∅) (region b Q F ∅)) q.2 := by
  intro q hq
  obtain ⟨i,hx,_⟩ := mem_lines.mp hq
  have y : q.2 ∈ region b Q F ∅ := wider (empty_subset _) hx
  apply available_all (v := u) u.span_eq
  intro r
  exact mem_lines.mpr ⟨r,by simpa using y,rfl⟩

variable [MeasurableSpace E] {ν : Measure E}

lemma gap_int (law : Logistic ν) (h : Step F S) (g : Switches b (edges I) Q) :
    Integrable (gap h g) ν :=
  ((int_top law (region_ne h.prev g S)).sup (int_top law (cap_ne b g h.ne))).sub
    (int_top law (region_ne h.prev g S))

variable [FiniteDimensional ℝ E] [BorelSpace E] (p : Price K E)

lemma diff_scalar (hp : Conic p) (law : Logistic ν) (h : Step F S) (g : Switches b (edges I) Q)
    (sub : T ⊆ S) : scalar p (region b Q F T ∪ cap b Q S) - scalar p (region b Q F T) =
      ∫ z, gap h g z ∂ν := by
  have t := region_ne h.prev g T
  have w : (region b Q F T ∪ cap b Q S).Nonempty := t.mono subset_union_left
  rw [scalar_formula p hp law w,scalar_formula p hp law t,
    ← integral_sub (int_top law w) (int_top law t)]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by dsimp only; rw [top_union t (cap_ne b g h.ne),gap_same h g sub]

theorem stage_cost (hp : Conic p) (law : Logistic ν) (hv : spans v)
    (h : Step F S) (g : Switches b (edges I) Q) :
    cost p (pool v b Q (insert S F)) - cost p (pool v b Q F) =
      rank v S * ∫ z, gap h g z ∂ν := by
  obtain ⟨u,T,e,r⟩ := adapt hv S
  have fullF := pool_full hv g h.prev
  have d := cap_ne b g (h.prev.valid _ h.prev.root)
  have a := region_ne h.prev g S
  have z := region_ne h.prev g ∅
  have upper := diminishing_cover p (panel_full u T d a) fullF
    (pool_above hv u T h.prev e.symm) (supply v S (cap b Q S))
  have lower := diminishing_cover p fullF (panel_full u T z z)
    (pool_below u T) (supply v S (cap b Q S))
  rw [panel_gain p u T d a e.symm,diff_scalar p hp law h g (Subset.refl S),r] at upper
  rw [panel_gain p u T z z e.symm,diff_scalar p hp law h g (empty_subset S),r] at lower
  rw [pool_add]
  exact le_antisymm upper lower

end AtgCheck.Scored
