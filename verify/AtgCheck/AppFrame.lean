import AtgCheck.AppDirectPrice

/-! Changing the ambient basis multiplies every color by the same
nonzero determinant, also when the coordinate type is changed. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable {S : Type} [Fintype R] [LinearOrder R] [Fintype S] [LinearOrder S]

lemma matrix_ne (A : (S → K) ≃ₗ[K] S → K) : (LinearMap.toMatrix' A.toLinearMap).det ≠ 0 := by
  refine Matrix.det_ne_zero_of_right_inverse (B := LinearMap.toMatrix' A.symm.toLinearMap) ?_
  rw [← LinearMap.toMatrix'_comp,show A.toLinearMap ∘ₗ A.symm.toLinearMap =
    LinearMap.id by ext; simp,LinearMap.toMatrix'_id]

omit [LinearOrder R] [Fintype R] in
lemma minor_map (A : (S → K) ≃ₗ[K] S → K) (v : Columns K I S) (e : S → I) :
    minor (A ∘ v) e = LinearMap.toMatrix' A.toLinearMap * minor v e := by
  ext i j
  exact (congrFun (LinearMap.toMatrix'_mulVec A.toLinearMap (v (e j))) i).symm

variable [LinearOrder I]

lemma determinant_map (A : (S → K) ≃ₗ[K] S → K) (v : Columns K I S) (s : Row I) :
    determinant (A ∘ v) s = determinant v s * (LinearMap.toMatrix' A.toLinearMap).det := by
  by_cases h : ∃ e : S → I, Picks e s
  · rw [determinant_eq _ h.choose_spec,minor_map,Matrix.det_mul,determinant_eq v h.choose_spec]
    ring
  simp [determinant,h]

lemma determinant_rows (v : Columns K I R) (f : S ≃ R) (s : Row I) :
    determinant (fun i => v i ∘ f) s = determinant v s * phase K (invs f) := by
  by_cases h : ∃ e : R → I, Picks e s
  · obtain ⟨e,p⟩ := h
    have t : Picks (e ∘ f) s := ⟨p.inj.comp f.injective,fun i => by
      rw [p.hit]; exact ⟨fun ⟨r,h⟩ => ⟨f.symm r,by simpa⟩,fun ⟨r,h⟩ => ⟨f r,h⟩⟩⟩
    have q : Picks f (1 : Row R) := ⟨f.injective,fun i => ⟨fun _ => f.surjective i,fun _ => rfl⟩⟩
    have eq : invs (e ∘ f) = invs f + invs e := by simpa [inversions,invs] using q.compose p.inj
    have d : minor (fun i => v i ∘ f) (e ∘ f) = (minor v e).submatrix f f := rfl
    rw [determinant_eq _ t,determinant_eq _ p,eq,d,Matrix.det_submatrix_equiv_self,phase_add]
    ring
  have no : ¬∃ g : S → I, Picks g s := by
    rintro ⟨g,p⟩
    refine h ⟨g ∘ f.symm,p.inj.comp f.symm.injective,fun i => ?_⟩
    rw [p.hit]
    exact ⟨fun ⟨r,h⟩ => ⟨f r,by simpa⟩,fun ⟨r,h⟩ => ⟨f.symm r,h⟩⟩
  simp [determinant,h,no]

theorem frame_seed (A : (R → K) ≃ₗ[K] S → K) (v : Columns K I R) :
    ∃ c : K, c ≠ 0 ∧ ∀ s, determinant (A ∘ v) s = determinant v s * c := by
  let f : S ≃ R := Fintype.equivOfCardEq (by simpa using A.symm.finrank_eq)
  let B := (LinearEquiv.funCongrLeft K K f).symm.trans A
  let w (i) := v i ∘ f
  refine ⟨phase K (invs f) * (LinearMap.toMatrix' B.toLinearMap).det,
    mul_ne_zero (phase_ne _) (matrix_ne B),fun s => ?_⟩
  have e : A ∘ v = B ∘ w := by
    funext i
    change A (v i) = A ((LinearEquiv.funCongrLeft K K f).symm
      ((LinearEquiv.funCongrLeft K K f) (v i)))
    rw [LinearEquiv.symm_apply_apply]
  rw [e,determinant_map,determinant_rows,mul_assoc]

variable [Fintype I]

lemma seed_scale {u w : Seed K I} {c : K} (h : ∀ s, w s = u s * c) (k : Degree I) (s : Sheet I n) :
    sector w k s = sector u k s * c ^ n := by
  simp [sector,signed,h,prod_mul_distrib,mul_assoc,ite_mul]

lemma res_scale {u w : Seed K I} {c : K} (h : ∀ s, w s = u s * c) (x : I → E) (k : Degree I) :
    (object u x n k).Res (object w x n k) :=
  res_mask (slots x n).local_id ((slots x n).pure_const (c ^ n)) (seed_scale h k)

lemma spans.map {v : Columns K I R} (hv : spans v) (A : (R → K) ≃ₗ[K] S → K) :
    spans (A ∘ v) := by
  obtain ⟨c,hc,h⟩ := frame_seed A v
  obtain ⟨s,hs⟩ := Function.ne_iff.mp ((spanning _).mpr hv)
  apply (spanning _).mp
  exact Function.ne_iff.mpr ⟨s,(h s).symm ▸ mul_ne_zero hs hc⟩

theorem frame (v : Columns K I R) (p : Price K E) (b : I → Pos E)
    (A : (R → K) ≃ₗ[K] S → K) (hv : spans v) : Φ (A ∘ v) p b = Φ v p b := by
  obtain ⟨c,hc,h⟩ := frame_seed A v
  have g (s) : determinant v s = determinant (A ∘ v) s * c⁻¹ := by simp [h,hc]
  have step {u w : Seed K I} {a : K} (hu : w ≠ 0) (hw : ∀ s, w s = u s * a)
      (x : I → E) (t : I → ℝ) (n : ℕ) : maximum w p x t n ≤ maximum u p x t n := by
    obtain ⟨k,hk,eq⟩ := best _ p x t hu n
    have r := res_scale (n := n) hw x k
    have live := (live_object ..).mp (r.ne ((live_object ..).mpr hk))
    refine eq.le.trans (le_trans ?_ (le_maximum _ p x t live))
    exact add_le_add_left (mul_le_mul_of_nonneg_left (p.res r) log_pos.le) _
  have e : amount (A ∘ v) p b = amount v p b := funext fun n =>
    le_antisymm (step ((spanning _).mpr (hv.map A)) h _ _ n) (step ((spanning _).mpr hv) g _ _ n)
  have lim := amount_limit _ p b (hv.map A)
  rw [e] at lim
  exact tendsto_nhds_unique lim (amount_limit _ _ _ hv)

end AtgCheck.Scored
