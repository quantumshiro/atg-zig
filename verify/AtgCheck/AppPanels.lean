import AtgCheck.AppGap

/-! Supplying a subspace on a new finite set of placements. The
increment depends only on the subspace, so one may use a basis
adapted to it separately at each step. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable {A B C D : Family K R E} {s t : Finset (Pos E)}

variable [Fintype R]

def supply (v : Columns K I R) (S : Finset I) (d : Finset (Pos E)) : Family K R E :=
  S.biUnion fun i => d.image fun x => (v i,x)

omit [Field K] in
lemma mem_supply {v : Columns K I R} {S : Finset I} {d : Finset (Pos E)} {q : Offer K R E} :
    q ∈ supply v S d ↔ q.2 ∈ d ∧ q.1 ∈ v '' (S : Set I) := by
  rcases q with ⟨a,b⟩
  simp only [supply,mem_biUnion,mem_image,Prod.mk.injEq,Set.mem_image,mem_coe]
  constructor
  · rintro ⟨i,hi,x,hx,e,rfl⟩
    exact ⟨hx,i,hi,e⟩
  rintro ⟨hb,i,hi,rfl⟩
  exact ⟨i,hi,b,hb,rfl,rfl⟩

omit [Fintype R] in
lemma available_space {v : Columns K I R} {S : Finset I} {x : Pos E}
    (h : ∀ i ∈ S, (v i,x) ∈ A) : space v S ≤ available A x := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact avail (h i hi)

lemma supplied {v : Columns K I R} {S : Finset I} {x : Pos E} (hx : x ∈ s) :
    space v S ≤ available (supply v S s) x :=
  available_space fun i hi => mem_supply.mpr ⟨hx,i,hi,rfl⟩

variable [LinearOrder R] (p : Price K E) {v : Columns K I R} {w : Columns K J R}
  {S : Finset I} {T : Finset J}

lemma supply_le (h : full A) (g : space v S ≤ space w T) (d : Finset (Pos E)) :
    cost p (A ∪ supply v S d) ≤ cost p (A ∪ supply w T d) := by
  refine cost_le p (h.mono subset_union_left) ?_
  intro q hq
  rcases mem_union.mp hq with r|r
  · exact avail (mem_union_left _ r)
  obtain ⟨hx,f⟩ := mem_supply.mp r
  exact avail_mono subset_union_right _ (supplied hx (g (Submodule.subset_span f)))

theorem supply_eq (h : full A) (g : space v S = space w T) (d : Finset (Pos E)) :
    cost p (A ∪ supply v S d) = cost p (A ∪ supply w T d) :=
  le_antisymm (supply_le p h g.le d) (supply_le p h g.ge d)

omit [LinearOrder R] [Field K] in
lemma add_lines [Fintype I] [DecidableEq I] (v : Columns K I R) (S : Finset I)
    (d : Finset (Pos E)) (f : I → Finset (Pos E)) :
    lines v f ∪ supply v S d = lines v (fun i => f i ∪ (if i ∈ S then d else ∅)) := by
  ext q
  rw [mem_union,mem_lines,mem_supply,mem_lines]
  constructor
  · rintro (⟨i,hi,e⟩|⟨h,i,hi,e⟩)
    · exact ⟨i,mem_union_left _ hi,e⟩
    exact ⟨i,mem_union_right _ (by rw [if_pos (show i ∈ S from hi)]; exact h),e⟩
  rintro ⟨i,h,e⟩
  rcases mem_union.mp h with a|a
  · exact Or.inl ⟨i,a,e⟩
  by_cases g : i ∈ S
  · rw [if_pos g] at a
    exact Or.inr ⟨a,i,g,e⟩
  simp [g] at a

def panel (u : Module.Basis R K (R → K)) (T : Finset R) (s t : Finset (Pos E)) :=
  lines u (fun r => if r ∈ T then t else s)

lemma panel_full (u : Module.Basis R K (R → K)) (T : Finset R)
    (hs : s.Nonempty) (ht : t.Nonempty) : full (panel u T s t) :=
  lines_full u.span_eq (fun _ => by split <;> assumption)

lemma panel_add (u : Module.Basis R K (R → K)) (T : Finset R)
    (s t d : Finset (Pos E)) :
    panel u T s t ∪ supply u T d = panel u T s (t ∪ d) := by
  rw [panel,add_lines,panel]
  congr 1
  funext r
  by_cases h : r ∈ T <;> simp [h]

theorem panel_gain (u : Module.Basis R K (R → K)) (T : Finset R)
    (hs : s.Nonempty) (ht : t.Nonempty) (g : space v S = space u T) (d : Finset (Pos E)) :
    cost p (panel u T s t ∪ supply v S d) - cost p (panel u T s t) =
      T.card * (scalar p (t ∪ d) - scalar p t) := by
  rw [supply_eq p (panel_full u T hs ht) g,panel_add,panel,panel,
    basis_lines _ _ _ (by intro r; split; exact ht.mono subset_union_left; exact hs),
    basis_lines _ _ _ (by intro r; split; exact ht; exact hs),← sum_sub_distrib]
  have eq (r : R) :
      scalar p (if r ∈ T then t ∪ d else s) - scalar p (if r ∈ T then t else s) =
        if r ∈ T then scalar p (t ∪ d) - scalar p t else 0 := by split <;> simp
  simp [eq,mul_sub]

end AtgCheck.Scored
