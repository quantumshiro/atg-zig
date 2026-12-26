import AtgCheck.AppEndpoint

/-! Share the diagonal index at the sites that can apply the coordinate
characters. The corrected tensor is an independent endpoint wire times
the tensor of the differences. -/
noncomputable section
namespace AtgCheck.Abelian
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical
open Finset
variable {K E C D J X Y : Type} [Field K]

open Copy Copy.LabelMask
variable [AddCommGroup C] [Fintype C] (M : Ket E D) (a b : E) (t : D → C)

variable [Fintype D] [Fintype J] (site : J → E) (H : Triangles K C)

def charged (z : EndIndex M C × (J → Index C)) : K :=
  @ite K (∀ i, z.2 i = z.1.1.1) (Classical.propDecidable _) (diagonal M t H z.1) 0

abbrev board (C : Type) [Fintype C] :=
  (endLayout M a b C).prod (Layout.shared site (Index C))

def Factors (K : Type) [Field K] : Prop :=
  ∀ χ : C → K, χ 0 = 1 → (∀ x y, χ (x+y) = χ x * χ y) →
    ∃ w : J → M.X → K, (∀ i, M.lay.At (site i) (w i)) ∧
      ∀ d, (∏ i, w i (M.word d)) = χ (t d)

lemma cancel_matrix (split : Factors M t site K) :
    (tensorObj (board M a b site C) (charged M t H)).Res
      ((Raw.edge K a b (Index C)).obj * M.obj K) := by
  choose w loc value using fun i =>
    split (fun x => H.entry x i i) (H.one i) (fun _ _ => H.law i _ _)
  let B := board M a b site C
  let L := B.prod (endLayout M a b C)
  let fee (j : J) (z : (EndIndex M C × (J → Index C)) × EndIndex M C) :=
    (w (z.1.2 j) j z.1.1.2)⁻¹
  have pure (j : J) : L.At (site j) (fee j) := by
    intro z v h
    unfold fee
    rw [show z.1.2 j = v.1.2 j from h.1.2 j rfl]
    exact congrArg Inv.inv (loc _ _ _ _ h.1.1.2)
  have keep : L.Local (endLayout M a b C) (fun z => z.1.1) := fun _ _ _ h => h.1.1
  let := Fintype.ofFinite M.X
  change B.Res (charged M t H) (endLayout M a b C) (tmul (wire (Index C) K) (M.indicator K))
  rw [Layout.res_iff]
  refine ⟨_,(Layout.pure_eq keep (Layout.local_snd _ _)).mul
    (Layout.pure_prod (T := fee) (s := univ) fun i _ => (pure i).pure),?_⟩
  intro y
  rw [Fintype.sum_prod_type,Fintype.sum_eq_single y]
  · rw [Fintype.sum_eq_single (fun _ : J => y.1.1)]
    · simp [charged,fee]
      rcases y with ⟨⟨i,j⟩,x⟩
      change wire _ _ (i,j) * M.indicator K x =
        diagonal M t H ((i,j),x) * (∏ u, w i u x)⁻¹
      by_cases h : i = j
      · subst j
        by_cases r : x ∈ Set.range M.word
        · obtain ⟨d,rfl⟩ := r
          have ne : H.entry (t d) i i ≠ 0 := by
            intro z
            have r := H.law i (t d) (-t d)
            rw [add_neg_cancel,H.one,z,zero_mul] at r
            exact one_ne_zero r
          rw [diagonal_value,value,mul_inv_cancel₀ ne]
          simp [wire,Ket.indicator]
        rw [diagonal_off M t H r]
        simp [Ket.indicator,r]
      have v : diagonal M t H ((i,j),x) = 0 :=
        not_ne_iff.mp fun e => h (diagonal_indices M t H e)
      simp [v,wire,h]
    intro u hu
    have bad : ¬ ∀ i, u i = y.1.1 := fun e => hu (funext e)
    simp [charged,bad]
  intro z hz
  simp [hz]

def ends (a b : E) : Bool → E := fun i => if i then b else a

lemma copy_cost [Infinite K] (p : Price K E) :
    p (tensorObj (board M a b site C) (charged M t H)) ≤
      p ((holder M a b t).obj K) +
        (p.width (Sum.elim (ends a b) site) - p.width (ends a b)) * bits (Index C) := by
  let : NeZero (Fintype.card C) := ⟨Fintype.card_pos.ne'⟩
  apply le_trans _ (add_le_add_left (trim M a b t H p) _)
  have hm := Copy.LabelMask.many p (ends a b) site (endLayout M a b C) (diagonal M t H)
    (fun z => z.1.1) (by
      intro i x y nx ny e
      cases i
      · exact e.1.1 rfl
      rw [diagonal_indices M t H nx,diagonal_indices M t H ny]
      exact e.1.2 rfl)
  dsimp only at hm
  convert hm using 1 <;> try rfl
  apply congrArg p
  apply congrArg (tensorObj (board M a b site C))
  funext z
  unfold charged
  split <;> simp_all

theorem returned [Infinite K] [IsAlgClosed K] [Nonempty D] (p : Price K E)
    (split : Factors M t site K) :
    p.d a b * bits C + p (M.obj K) ≤ p ((holder M a b t).obj K) +
      (p.width (Sum.elim (ends a b) site) - p.width (ends a b)) * bits C := by
  let : NeZero (Fintype.card C) := ⟨Fintype.card_pos.ne'⟩
  obtain ⟨h⟩ := translations K C
  have v := (p.res (cancel_matrix M a b t site h split)).trans (copy_cost M a b t site h p)
  have e : bits (Index C) = bits C := by simp [bits,Index,Nat.card_eq_fintype_card]
  rw [p.mul (Raw.edge_ne K a b (Index C)) M.nonzero,p.edge,e] at v
  exact v

end AtgCheck.Abelian
