import AtgCheck.AppFlag

/-! Simultaneous triangularization of translations. Matrix entries are
expressed as two independent changes of basis, one at each endpoint.
Characters may occur more than once. -/
noncomputable section
namespace AtgCheck.Abelian
open Finset Module
open scoped Classical
variable (K C : Type) [Field K] [AddCommGroup C] [Fintype C]

abbrev Index (C : Type) [Fintype C] := Fin (Fintype.card C)

def translate (a : C) : Module.End K (C → K) where
  toFun v x := v (x-a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype C] in
lemma translate_add (a b : C) : translate K C (a+b) = (translate K C a).comp (translate K C b) := by
  apply LinearMap.ext
  intro v
  funext x
  change v (x-(a+b)) = v (x-a-b)
  rw [sub_add_eq_sub_sub]

omit [Fintype C] in
lemma translate_zero : translate K C 0 = LinearMap.id := by
  apply LinearMap.ext
  intro v
  funext x
  change v (x-0) = v x
  rw [sub_zero]

omit [Fintype C] in
lemma translate_comm : Commutes (translate K C) := by
  intro i j x
  have h := congrArg (fun L : Module.End K (C → K) => L x)
    ((translate_add K C i j).symm.trans ((congrArg _ (add_comm i j)).trans (translate_add K C j i)))
  exact h

structure Triangles where
  left : C → Index C → K
  right : C → Index C → K
  entry : C → Index C → Index C → K
  sum : ∀ a i j, entry a i j = ∑ c, left c i * right (c+a) j
  zero : ∀ a i j, i < j → entry a i j = 0
  one : ∀ i, entry 0 i i = 1
  law : ∀ i a b, entry (a+b) i i = entry a i i * entry b i i

theorem translations [IsAlgClosed K] : Nonempty (Triangles K C) := by
  obtain ⟨b,tri⟩ := simultaneous (translate K C) (translate_comm K C)
    (Fintype.card C) Fintype.card_pos (Module.finrank_fintype_fun_eq_card K).symm
  let m (a : C) := LinearMap.toMatrix b b (translate K C a)
  refine ⟨fun c i => b i c,fun c j => b.repr (Pi.single c 1) j,fun a i j => m a j i,
    ?_,fun a i j lt => tri a j i lt,?_,?_⟩
  · intro a i j
    have e : translate K C a (b i) = ∑ c, b i c • (Pi.single (c+a) (1:K) : C → K) := by
      funext x
      rw [Finset.sum_apply,Fintype.sum_eq_single (x-a)]
      · simp [translate]
      intro c hc
      have ne : x ≠ c+a := fun h => hc (eq_sub_iff_add_eq.mpr h.symm)
      simp [ne]
    unfold m
    rw [LinearMap.toMatrix_apply,e,map_sum,Finsupp.finsetSum_apply]
    simp only [map_smul,Finsupp.smul_apply,smul_eq_mul]
  · intro i
    simp [m,translate_zero]
  intro i a d
  unfold m
  rw [translate_add,LinearMap.toMatrix_comp b b b, Matrix.mul_apply, Fintype.sum_eq_single i]
  intro j ne
  rcases lt_or_gt_of_ne ne with l|l
  · rw [tri a _ _ l,zero_mul]
  rw [tri d _ _ l,mul_zero]

end AtgCheck.Abelian
