import AtgCheck.CheckIdeal

/-! Contract the checks by a local restriction. -/
noncomputable section
namespace AtgCheck.Volume
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology
variable {E T C D K : Type}

variable {b : Bundle E}
namespace Tiling
variable (a : Tiling b T C D) {r : ℕ}

variable [Add E] (o : T → E) (z : C → E)

def placement (i : Leg b D r) := z (a.plug i.1.1 i.1.2 (.inr i.2.1))

def fits : Prop :=
  ∀ j i t, z (a.plug j i (.inl t)) = o t + b.loc j i

def outside (r : ℕ) := legs (Alpha b D r) (a.placement z)

lemma reading (h : a.fits o z) (c : C) (k : Fin r) (j) (i : b.P j) :
    ((stack b o r).prod (a.outside z r)).At (z c)
      (fun v => a.read v.1 v.2 c k j i) := by
  intro x y eq
  unfold read
  cases e : (a.plug j i).symm c with
  | inl t =>
    have hc : c = a.plug j i (.inl t) := (a.plug j i).symm_apply_eq.mp e
    have ez : z c = o t + b.loc j i := (congrArg z hc).trans (h _ _ _)
    exact eq.1 t k (b.loc j i) ez.symm j i rfl
  | inr d =>
    have hc : c = a.plug j i (.inr d) := (a.plug j i).symm_apply_eq.mp e
    exact eq.2 (⟨j,i⟩,d,k) (congrArg z hc)

variable [Finite C] [RCLike K]

lemma local_checks (h : a.fits o z) (s : Lines b C r) :
    ((stack b o r).prod (a.outside z r)).Pure
      (fun v => if a.syndrome v.1 v.2 = s then (1:K) else 0) := by
  let L := (stack b o r).prod (a.outside z r)
  let M := legs (fun _ => Fin r → Labels b) z
  have read : L.Local M (fun v => a.syndrome v.1 v.2) := by
    intro w x y eq c hc
    subst w
    funext k j
    let := cyclic (b.A j)
    exact Finset.sum_congr rfl fun i _ => a.reading o z h c k j i _ _ eq
  have const : L.Local M (fun _ => s) := fun _ _ _ _ _ _ => rfl
  exact Layout.pure_eq read const

lemma bucket_price [Fintype T] [Fintype D] (h : a.fits o z) (s : Lines b C r)
    (u : PureSigns K (stack b o r) ∅) (x : Tiles b T r → K) :
    (tensorObj (stack b o r) x).Res
      (tensorObj (a.outside z r) (bucket a.syndrome s u x)) :=
  bucket_res u (a.local_checks (K := K) o z h s) x

end Tiling
end AtgCheck.Volume
