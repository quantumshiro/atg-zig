import AtgCheck.ModularLaws
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Bipartite flattenings in Lemma 5.2. Rectangular matrices, including
zero-dimensional factors, are mutually restrictable with the identity
of size rank. Thus every two-site spectral point evaluates rank. -/
noncomputable section
namespace AtgCheck.Cut
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical
variable {K R C A B : Type} [Field K] [Fintype R] [Fintype C] [Fintype A] [Fintype B]

abbrev format (R C : Type) := (Layout.atom false R).prod (Layout.atom true C)
def matrix (M : Matrix R C K) : Obj K Bool :=
  (Raw.of (format R C) (fun p => M p.1 p.2)).obj

theorem restrict (M : Matrix R C K) (U : Matrix A R K) (V : Matrix C B K) :
    (matrix M).Res (matrix (U*M*V)) := by
  let L := (format R C).prod (format A B)
  have left : L.At false (fun p => U p.2.1 p.1.1) := fun _ _ h =>
    congrArg₂ U (h.2.1 rfl) (h.1.1 rfl)
  have right : L.At true (fun p => V p.1.2 p.2.2) := fun _ _ h =>
    congrArg₂ V (h.1.2 rfl) (h.2.2 rfl)
  rw [matrix,matrix,Obj.res_obj]
  change (format R C).Res (fun p => M p.1 p.2) (format A B) _
  rw [Layout.res_iff]
  refine ⟨_,left.pure.mul right.pure,fun p => ?_⟩
  simp only [Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma factor (M : Matrix R C K) :
    ∃ (U : Matrix R (Fin M.rank) K) (V : Matrix (Fin M.rank) C K)
      (L : Matrix (Fin M.rank) R K) (D : Matrix C (Fin M.rank) K),
      U*V = M ∧ L*U = 1 ∧ V*D = 1 := by
  let f := Matrix.toLin' M
  let E := LinearMap.range f
  let e : E ≃ₗ[K] (Fin M.rank → K) :=
    LinearEquiv.ofFinrankEq _ _ (by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      unfold E f
      rw [Matrix.toLin'_apply']
      rfl)
  let u := E.subtype.comp e.symm.toLinearMap
  let v := e.toLinearMap.comp f.rangeRestrict
  have uv : u.comp v = f := by
    ext x i
    simp [u,v,E]
  have inj : Function.Injective u := Subtype.val_injective.comp e.symm.injective
  have surj : Function.Surjective v := by
    intro y
    obtain ⟨x,hx⟩ := (e.symm y).property
    refine ⟨x,?_⟩
    change e (f.rangeRestrict x) = y
    rw [show f.rangeRestrict x = e.symm y from Subtype.ext hx,e.apply_symm_apply]
  obtain ⟨l,hl⟩ := LinearMap.exists_leftInverse_of_injective u (LinearMap.ker_eq_bot.mpr inj)
  obtain ⟨d,hd⟩ := LinearMap.exists_rightInverse_of_surjective v (LinearMap.range_eq_top.mpr surj)
  refine ⟨Matrix.toLin'.symm u, Matrix.toLin'.symm v, Matrix.toLin'.symm l, Matrix.toLin'.symm d,
    Matrix.toLin'.injective ?_,Matrix.toLin'.injective ?_,Matrix.toLin'.injective ?_⟩
  · rw [Matrix.toLin'_mul,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,uv]
  · rw [Matrix.toLin'_mul,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,
      Matrix.toLin'_one,hl]
  · rw [Matrix.toLin'_mul,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,
      Matrix.toLin'_one,hd]

theorem identity (K A : Type) [Field K] [Fintype A] [DecidableEq A] :
    (Raw.label K (id : Bool → Bool) A).obj = matrix (1 : Matrix A A K) := by
  rw [matrix,Raw.obj_eq]
  refine .inl ⟨Equiv.boolArrowEquivProd A,?_,?_⟩
  · intro s x y h
    change (s = false → x false = y false) ∧ (s = true → x true = y true)
    exact ⟨h false,h true⟩
  · intro x
    change shared Bool A K x = (1 : Matrix A A K) (x false) (x true)
    by_cases hx : x false = x true
    · simp [shared,Matrix.one_apply,Bool.forall_bool,hx]
    · simp [shared,Bool.forall_bool,hx]

theorem evaluation (φ : Point K Bool) (M : Matrix R C K) : φ (matrix M) = M.rank := by
  obtain ⟨u,v,l,d,uv,lu,vd⟩ := factor M
  have id := φ.diag (Fin M.rank)
  rw [Fintype.card_fin,identity] at id
  apply le_antisymm
  · have le := φ.res (restrict (1 : Matrix (Fin M.rank) _ K) u v)
    rw [Matrix.mul_one,uv,id] at le
    exact le
  · have le := φ.res (restrict M l d)
    have e : l*M*d = 1 := (congrArg (fun N => l*N*d) uv.symm).trans (by
      rw [← Matrix.mul_assoc,lu,Matrix.one_mul,vd])
    rw [e,id] at le
    exact le

variable {X Y S : Type}

def site (L : Layout Bool X) (s : Bool) : Setoid X :=
  ⟨L.rel s,L.equivalence s⟩

abbrev Axis (L : Layout Bool X) (s : Bool) := Quotient (site L s)

def chart (L : Layout Bool X) : X ≃ Axis L false × Axis L true :=
  Equiv.ofBijective (fun x => (Quotient.mk _ x, Quotient.mk _ x)) (by
    constructor
    · intro x y e
      apply L.separate
      rintro (_|_)
      · exact Quotient.exact (congrArg Prod.fst e : (Quotient.mk (site L false) x) = _)
      · exact Quotient.exact (congrArg Prod.snd e : (Quotient.mk (site L true) x) = _)
    · rintro ⟨a,b⟩
      induction a using Quotient.inductionOn with
      | _ a =>
        induction b using Quotient.inductionOn with
        | _ b =>
          obtain ⟨x,h⟩ := L.glue a (fun i => cond i b a)
          exact ⟨x,Prod.ext (Quotient.sound (h false)) (Quotient.sound (h true))⟩)

def flatten (L : Layout Bool X) (u : X → K) : Matrix (Axis L false) (Axis L true) K :=
  fun i j => u ((chart L).symm (i,j))

variable [Fintype X] [Fintype Y]

theorem flatten_eq (L : Layout Bool X) (u : X → K) :
    (Raw.of L u).obj = matrix (flatten L u) := by
  rw [matrix,Raw.obj_eq]
  refine .inl ⟨chart L,?_,fun x => (congrArg u ((chart L).symm_apply_apply x)).symm⟩
  intro s x y h
  exact ⟨fun e => Quotient.sound (e ▸ h),fun e => Quotient.sound (e ▸ h)⟩

theorem flatten_rank (φ : Point K Bool) (L : Layout S X) (u : X → K) (f : S → Bool) :
    φ (Obj.map f (Raw.of L u).obj) = (flatten (L.map f) u).rank := by
  rw [← Raw.map_obj]
  change φ (Raw.of (L.map f) u).obj = _
  rw [flatten_eq,evaluation]

theorem monotone {L : Layout S X} {M : Layout S Y} {u : X → K} {v : Y → K}
    (h : BelowMod (Raw.of L u).obj (Raw.of M v).obj) (f : S → Bool) :
    (flatten (L.map f) u).rank ≤ (flatten (M.map f) v).rank := by
  obtain ⟨φ,m⟩ := MenuPoint.exists_modular K Bool
  have le := m _ _ (MenuPoint.respect_map f h)
  rw [flatten_rank,flatten_rank] at le
  exact_mod_cast le

theorem comparison [Fintype S] [Nonempty S] {L : Layout S X} {M : Layout S Y}
    {u : X → ℚ} {v : Y → ℚ} {r : ℕ} (hv : ∀ y, Paper.Height r (v y))
    (h : Paper.Compare L u M v) (f : S → Bool) :
    (flatten (L.map f) u).rank ≤ (flatten (M.map f) v).rank :=
  monotone (Paper.to_order hv h) f

end AtgCheck.Cut
