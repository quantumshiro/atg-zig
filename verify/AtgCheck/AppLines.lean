import AtgCheck.AppDiminish

/-! Rank one and a list of independent lines with possibly different
finite sets of placements on each. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable {A B C D : Family K R E} {s t : Finset (Pos E)}

def ones (K I : Type) [One K] : Columns K I Unit := fun _ _ => 1

lemma ones_span (K I : Type) [Field K] [Nonempty I] : spans (ones K I) := by
  refine Submodule.eq_top_iff'.mpr fun x => ?_
  obtain ⟨i⟩ := ‹Nonempty I›
  rw [show x = x () • ones K I i by funext l; cases l; simp [ones]]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

def line (K : Type) [Field K] (s : Finset (Pos E)) : Family K Unit E :=
  s.image fun b => (fun _ : Unit => (1:K),b)

lemma line_full (K : Type) [Field K] (hs : s.Nonempty) : full (line K s) := by
  obtain ⟨b,hb⟩ := hs
  have h : (ones K Unit () ,b) ∈ line K s := mem_image.mpr ⟨b,hb,rfl⟩
  exact (ones_span K Unit).fibers (a := fun _ => b) (b := pos _) (fun _ => avail h)

variable (p : Price K E)

def scalar (s : Finset (Pos E)) := cost p (line K s)

lemma scalar_present [Fintype I] [LinearOrder I] [Nonempty I] (b : I → Pos E) :
    scalar p (univ.image b) = Φ (ones K I) p b := by
  rw [scalar,line,image_image]
  exact present _ _ _ (ones_span K I)

lemma scalar_mono (hs : s.Nonempty) (g : s ⊆ t) : scalar p s ≤ scalar p t :=
  cost_mono p (line_full K hs) (image_mono _ g)

variable [Fintype R] [LinearOrder R]

def lines (v : Columns K I R) [Fintype I] (s : I → Finset (Pos E)) : Family K R E :=
  univ.biUnion fun i => (s i).image fun x => (v i,x)

omit [LinearOrder R] [Field K] in
lemma mem_lines {v : Columns K I R} [Fintype I] {s : I → Finset (Pos E)} {q : Offer K R E} :
    q ∈ lines v s ↔ ∃ i, q.2 ∈ s i ∧ v i = q.1 := by
  rcases q with ⟨z,b⟩
  simp [lines]

omit [LinearOrder R] in
lemma lines_full {v : Columns K I R} [Fintype I] {s : I → Finset (Pos E)}
    (hv : spans v) (hs : ∀ i, (s i).Nonempty) : full (lines v s) := by
  choose b hb using hs
  exact hv.fibers (a := b) (b := pos _) fun i => avail (mem_lines.mpr ⟨i,hb i,rfl⟩)

def coord (e : Module.Basis R K (R → K)) : (R ×ₗ Unit → K) ≃ₗ[K] R → K :=
  let f : R ≃ R ×ₗ Unit :=
    ⟨fun i => toLex (i,()),fun i => (ofLex i).1,fun _ => rfl,fun _ => rfl⟩
  (LinearEquiv.funCongrLeft K K f).trans e.equivFun.symm

lemma coord_apply (e : Module.Basis R K (R → K)) (r : R) (i : I) :
    coord e (block (fun _ : R => ones K I) (toLex (r,i))) = e r := by
  apply e.equivFun.injective
  change e.equivFun (e.equivFun.symm (fun j =>
    block (fun _ : R => ones K I) (toLex (r,i)) (toLex (j,())))) = _
  rw [LinearEquiv.apply_symm_apply]
  funext j
  simp [block,ones,Module.Basis.equivFun_self,eq_comm]

lemma independent [Fintype I] [LinearOrder I] [Nonempty I] (e : Module.Basis R K (R → K))
    (b : R → I → Pos E) :
    cost p (lines e (fun r => univ.image (b r))) = ∑ r, scalar p (univ.image (b r)) := by
  let v := block (fun _ : R => ones K I)
  have hv : spans v := block_spans _ (fun _ => ones_span K I)
  have eq : lines e (fun r => univ.image (b r)) = offers (coord e ∘ v) (collect b) := by
    ext q
    rw [mem_lines]
    constructor
    · rintro ⟨r,hr,h⟩
      obtain ⟨i,_,g⟩ := mem_image.mp hr
      exact mem_image.mpr ⟨toLex (r,i),mem_univ _,Prod.ext ((coord_apply e r i).trans h) g⟩
    intro h
    obtain ⟨l,_,rfl⟩ := mem_image.mp h
    obtain ⟨⟨r,i⟩,rfl⟩ := toLex.surjective l
    exact ⟨r,mem_image.mpr ⟨i,mem_univ _,rfl⟩,(coord_apply e r i).symm⟩
  rw [eq,present _ _ _ (hv.map _),frame _ _ _ _ hv,direct_sum _ p b (fun _ => ones_span K I)]
  exact sum_congr rfl fun r _ => (scalar_present p (b r)).symm

theorem basis_lines (e : Module.Basis R K (R → K)) (s : R → Finset (Pos E))
    (hs : ∀ r, (s r).Nonempty) : cost p (lines e s) = ∑ r, scalar p (s r) := by
  let J := ∀ r : R, ↥(s r)
  choose a ha using hs
  let base : J := fun r => ⟨a r,ha r⟩
  let := Fintype.ofFinite J
  let := enumerate J
  let : Nonempty J := ⟨base⟩
  let b (r : R) (j : J) := (j r).val
  have eq (r : R) : univ.image (b r) = s r := by
    ext x
    constructor
    · intro h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact (j r).prop
    intro h
    refine mem_image.mpr ⟨Function.update base r ⟨x,h⟩,mem_univ _,?_⟩
    simp [b]
  simpa only [eq] using independent p e b

omit [Fintype R] [LinearOrder R] in
lemma available_all {v : Columns K I R} (hv : spans v)
    {x : Pos E} (hx : ∀ i, (v i,x) ∈ A) (z : R → K) : z ∈ available A x := by
  have le : Submodule.span K (Set.range v) ≤ available A x := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact avail (hx i)
  exact le ((Submodule.eq_top_iff'.mp hv) z)

omit [LinearOrder R] in
lemma lines_all {v : Columns K I R} [Fintype I] (hv : spans v)
    {x : Pos E} (h : x ∈ s) (z : R → K) :
    z ∈ available (lines v (fun _ => s)) x :=
  available_all hv (fun i => mem_lines.mpr ⟨i,h,rfl⟩) z

theorem common [Fintype I] (v : Columns K I R) (hv : spans v) (hs : s.Nonempty) :
    cost p (lines v (fun _ => s)) = Fintype.card R * scalar p s := by
  let e := Pi.basisFun K R
  have he : spans e := e.span_eq
  have eq : cost p (lines v (fun _ => s)) = cost p (lines e (fun _ => s)) := by
    apply le_antisymm
    · refine cost_le p (lines_full hv (fun _ => hs)) ?_
      intro q h
      obtain ⟨i,g,_⟩ := mem_lines.mp h
      exact lines_all he g _
    refine cost_le p (lines_full he (fun _ => hs)) ?_
    intro q h
    obtain ⟨i,g,_⟩ := mem_lines.mp h
    exact lines_all hv g _
  rw [eq,basis_lines p e _ (fun _ => hs)]
  simp

end AtgCheck.Scored
