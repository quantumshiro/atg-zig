import AtgCheck.Tiling

/-! The syndrome and the incoming symbols determine all tile labels
and all remaining outside symbols, for every choice of one port per label. -/
noncomputable section
namespace AtgCheck.Volume
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology
variable {E T C D K : Type}

variable {b : Bundle E}
namespace Tiling
variable (a : Tiling b T C D) {r : ℕ}

variable [Fintype D] (p : Pivot b)

def record (p : Pivot b) (v : Lines b T r × Outside b D r) : Lines b C r × In b D r p :=
  (a.syndrome (spread v.1) v.2,fun i => v.2 i.val)

lemma in_eq {v w : Lines b T r × Outside b D r}
    (h : a.record p v = a.record p w) {j} {i : b.P j} (hi : i ≠ p j) (d : D) (k : Fin r) :
    v.2 (⟨j,i⟩,d,k) = w.2 (⟨j,i⟩,d,k) :=
  congrFun (congrArg Prod.snd h) ⟨(⟨j,i⟩,d,k),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩

lemma recover_at {v w : Lines b T r × Outside b D r}
    (h : a.record p v = a.record p w) (j) (k : Fin r) (t : T)
    (above : ∀ t', a.height j (p j) t < a.height j (p j) t' → v.1 t' k j = w.1 t' k j) :
    v.1 t k j = w.1 t k j := by
  let c := a.plug j (p j) (.inl t)
  have aux (i) (ne : i ≠ p j) :
      a.read (spread v.1) v.2 c k j i = a.read (spread w.1) w.2 c k j i := by
    unfold read
    cases e : (a.plug j i).symm c with
    | inl t' =>
      have eq : c = a.plug j i (.inl t') := (a.plug j i).symm_apply_eq.mp e
      exact above t' (a.later j _ _ t t' ne eq)
    | inr d => exact a.in_eq p h ne d k
  have u := a.solve (x := spread v.1) (x' := spread w.1) (y := v.2) (y' := w.2)
    (congrArg Prod.fst h) c k j (p j) aux
  simp only [c,read_inside] at u
  exact u

lemma internal [Fintype T] {v w : Lines b T r × Outside b D r}
    (h : a.record p v = a.record p w) : v.1 = w.1 := by
  funext t k j
  by_contra bad
  let s := Finset.univ.filter (fun t => v.1 t k j ≠ w.1 t k j)
  obtain ⟨u,hu,best⟩ := s.exists_max_image (a.height j (p j))
    ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩⟩
  refine (Finset.mem_filter.mp hu).2 (a.recover_at p h j k u ?_)
  intro t' above
  exact by_contra fun ne =>
    above.not_ge (best t' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩))

theorem unique [Fintype T] : Function.Injective (a.record (r := r) p) := by
  intro v w h
  have inside := a.internal p h
  refine Prod.ext inside ?_
  funext ⟨⟨j,i⟩,d,k⟩
  by_cases e : i = p j
  · subst i
    let c := a.plug j (p j) (.inr d)
    have aux (i) (ne : i ≠ p j) :
        a.read (spread v.1) v.2 c k j i = a.read (spread w.1) w.2 c k j i := by
      unfold read
      cases (a.plug j i).symm c with
      | inl t => rw [inside]; rfl
      | inr u => exact a.in_eq p h ne u k
    have u := a.solve (x := spread v.1) (x' := spread w.1) (y := v.2) (y' := w.2)
      (congrArg Prod.fst h) c k j (p j) aux
    simpa only [c,read_out] using u
  exact a.in_eq p h e d k

end Tiling
end AtgCheck.Volume
