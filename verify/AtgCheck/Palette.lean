import AtgCheck.PaperMaps

/-! Palette argument for arbitrary tensor supplies. A fixed finite alphabet
of local restrictions uses only polynomially many products of entries.
This extends the stencil method in OpenAI's Flats.Stamp from wire stocks
to a general tensor with specified bases. -/
noncomputable section
namespace AtgCheck.Paper
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter Topology
open scoped Classical Pointwise

variable {S X Y Z : Type} {M : Layout S Y} {L : Layout S X} {N : Layout S Z} {m n : ℕ}

/-- Place two maps on disjoint blocks of a power of the same supply. -/
def Maps.join (a : Maps (M.pow m) L) (b : Maps (M.pow n) N) :
    Maps (M.pow (m+n)) (L.prod N) where
  entry s y x := a.entry s (fun i => y (Fin.castAdd n i)) x.1 *
    b.entry s (fun i => y (Fin.natAdd m i)) x.2
  site s _ _ _ _ hy hx := congrArg₂ (· * ·)
    (a.site s _ _ _ _ (fun _ => hy _) hx.1) (b.site s _ _ _ _ (fun _ => hy _) hx.2)

variable [Fintype S] [Fintype Y]

lemma Maps.join_run (a : Maps (M.pow m) L) (b : Maps (M.pow n) N) (v : Y → ℚ)
    (x : X × Z) : (a.join b).run (tpow v (m+n)) x =
       a.run (tpow v m) x.1 * b.run (tpow v n) x.2 := by
  unfold run
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.appendEquiv m n).symm _ _ ?_
  intro y
  simp only [join, Fin.appendEquiv_symm_apply, Finset.prod_mul_distrib]
  unfold tpow tpi
  rw [Fin.prod_univ_add]
  exact mul_mul_mul_comm _ _ _ _

def Placed (M : Layout S Y) (v : Y → ℚ) (n : ℕ) (P : Set ℚ) (x : Obj ℚ S) : Prop :=
  ∃ (t : Raw ℚ S) (a : Maps (M.pow n) t.lay),
    t.obj = x ∧ a.Colors P ∧ a.run (tpow v n) = t.val

variable {v : Y → ℚ} {P P' : Set ℚ} {x z : Obj ℚ S}

lemma Placed.mono (h : Placed M v n P x) (hp : P ⊆ P') : Placed M v n P' x := by
  obtain ⟨t,a,e,hc,r⟩ := h
  exact ⟨t,a,e,fun s y i => hp (hc s y i),r⟩

lemma Placed.mul (h : Placed M v m P x) (k : Placed M v n P' z) :
    Placed M v (m+n) (P*P') (x*z) := by
  obtain ⟨t,a,rfl,hc,r⟩ := h
  obtain ⟨u,b,rfl,hb,e⟩ := k
  refine ⟨t.prod u, a.join b, rfl, fun s y i => Set.mul_mem_mul (hc ..) (hb ..), ?_⟩
  funext y
  rw [Maps.join_run, e, r]
  rfl

lemma Placed.one (M : Layout S Y) (v : Y → ℚ) : Placed M v 0 1 1 := by
  refine ⟨Raw.one ℚ S, ⟨fun _ _ _ => 1, fun _ _ _ _ _ _ _ => rfl⟩,
    rfl, fun _ _ _ => rfl, ?_⟩
  funext x
  change (∑ y : Fin 0 → Y, tpow v 0 y * ∏ _ : S, (1:ℚ)) = 1
  simp [tpow, tpi]

variable [Nonempty S]

lemma Placed.seed (h : (n,x) ∈ Packets {(Raw.of M v).obj}) :
    ∃ P : Set ℚ, P.Finite ∧ Placed M v n P x := by
  obtain ⟨y,hy,hyx⟩ := h
  change y ∈ ({(Raw.of M v).obj} : Set _) ^ n at hy
  rw [Set.singleton_pow, Set.mem_singleton_iff, ← Raw.power_obj] at hy
  obtain ⟨t,rfl⟩ := x.exists_rep
  subst y
  obtain ⟨a,h⟩ := Maps.of_res (M := M.pow n) (L := t.lay) (u := t.val)
    (v := tpow v n) hyx
  exact ⟨Set.range (fun i : S × (Fin n → Y) × t.X => a.entry i.1 i.2.1 i.2.2),
    Set.finite_range _, t, a, rfl, fun s y x => ⟨(s,y,x),rfl⟩, h⟩

theorem colors {A : Alpha ℚ S} (hf : A.Finite) (ha : A ⊆ Packets {(Raw.of M v).obj}) :
    ∃ P : Set ℚ, P.Finite ∧ ∀ n, ∀ x ∈ Words A n, Placed M v n (P^n) x := by
  choose f fin good using fun i : A => Placed.seed (n := i.val.1) (x := i.val.2) (ha i.prop)
  let P := insert 1 (⋃ i, f i)
  let : Finite A := hf
  refine ⟨P, (Set.finite_iUnion fin).insert _, fun n x h => ?_⟩
  apply word_induction (p := fun m u => Placed M v m (P^m) u) h
  · rw [pow_zero]; exact Placed.one M v
  · intro k t hk ht
    let i : A := ⟨(k,t),ht⟩
    have sub : f i ⊆ P := (Set.subset_iUnion _ i).trans (Set.subset_insert ..)
    have g := Set.pow_subset_pow_right (show 1 ∈ P from Set.mem_insert ..) hk
    rw [pow_one] at g
    exact (good i).mono (sub.trans g)
  · intro m x n z hg hh
    rw [pow_add]
    exact hg.mul hh

variable [Fintype X]

omit [Nonempty S] in
lemma Placed.spans {u : X → ℚ} [Fintype P]
    (h : Placed M v n P (Raw.of L u).obj) :
    ∃ a : (S → P) → Maps (M.pow n) L, (∀ j, (a j).Signed) ∧
      ∀ f : X → ℚ, (∀ j, f ⬝ᵥ (a j).run (tpow v n) = 0) → f ⬝ᵥ u = 0 := by
  obtain ⟨t,b,e,colors,run⟩ := h
  rcases Raw.obj_eq.mp e.symm with ⟨i,hi,hv⟩ | h0
  · let c := b.pull (N := L) i hi
    have hc : c.Colors P := fun s y x => colors s y _
    refine ⟨fun j => c.filter j, fun j => c.signed_filter j, fun f hf => ?_⟩
    have he (x : X) : u x = c.run (tpow v n) x := by
      rw [show u x = t.val (i x) from hv x, ← run]
      rfl
    simp only [dotProduct, he, Maps.color_expansion hc, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp_rw [mul_left_comm (f _) (∏ s, (j s).val)]
    rw [← Finset.mul_sum, show (∑ x, f x * (c.filter j).run (tpow v n) x) = 0 from hf j, mul_zero]
  exact ⟨fun _ => ⟨fun _ _ _ => 0, fun _ _ _ _ _ _ _ => rfl⟩,
    fun _ _ _ _ => Coeff.zero, fun f _ => by rw [show u = 0 from h0.1, dotProduct_zero]⟩

end AtgCheck.Paper
