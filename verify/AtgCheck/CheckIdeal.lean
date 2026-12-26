import AtgCheck.CheckCount
import AtgCheck.CheckSweep
import AtgCheck.StackSupport

/-! Every choice of the parity right-hand sides and local signs
gives a signed boundary code. The chosen pivot may vary by label. -/
noncomputable section
namespace AtgCheck.Volume
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology
variable {E T C D K : Type}

variable {b : Bundle E}
namespace Tiling
variable (a : Tiling b T C D) {r : ℕ}

variable [Fintype T] [Fintype C] [Fintype D]

lemma bijective (p : Pivot b) : Function.Bijective (a.record (r := r) p) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨a.unique p,size_equation b D r a p⟩

variable [RCLike K] {L : Layout E (Tiles b T r)} (s : Lines b C r) (u : PureSigns K L ∅)

def boundary := bucket a.syndrome s u (stackY K b T r)

omit [Fintype C] [Fintype D] in
lemma active {y : Outside b D r} (live : a.boundary s u y ≠ 0) :
    ∃ v : Lines b T r, a.syndrome (spread v) y = s := by
  by_contra! h
  apply live
  unfold boundary bucket
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : stackY K b T r x = 0
  · simp [hx]
  obtain ⟨v,rfl⟩ := stack_support x hx
  simp [h v]

omit [Fintype C] in
lemma evaluate {y : Outside b D r} {v : Lines b T r} (h : a.syndrome (spread v) y = s) :
    a.boundary s u y = u.val (spread v) := by
  unfold boundary bucket
  rw [Fintype.sum_eq_single (spread v)]
  · rw [if_pos h,spread_value,one_mul]
  intro x ne
  by_cases hx : stackY K b T r x = 0
  · simp [hx]
  obtain ⟨v',rfl⟩ := stack_support x hx
  have off : a.syndrome (spread v') y ≠ s := by
    intro hv
    let p : Pivot b := fun _ => Classical.ofNonempty
    have eq : a.record p (v',y) = a.record p (v,y) := Prod.ext (hv.trans h.symm) rfl
    exact ne (congrArg spread (congrArg Prod.fst (a.unique p eq)))
  rw [if_neg off,zero_mul]

omit [Fintype C] in
theorem signed (y) : a.boundary s u y = 0 ∨ a.boundary s u y = 1 ∨ a.boundary s u y = -1 := by
  by_cases h : a.boundary s u y = 0
  · exact .inl h
  obtain ⟨v,hv⟩ := a.active s u h
  rw [a.evaluate s u hv]
  exact .inr (u.sign _)

theorem decode (p : Pivot b) :
    Function.Bijective (fun y : Function.support (a.boundary s u) =>
      fun i : incoming b D r p => y.val i.val) := by
  constructor
  · intro y z eq
    obtain ⟨v,hv⟩ := a.active s u y.prop
    obtain ⟨w,hw⟩ := a.active s u z.prop
    have h : a.record p (v,y.val) = a.record p (w,z.val) := Prod.ext (hv.trans hw.symm) eq
    exact Subtype.ext (congrArg Prod.snd (a.unique p h))
  intro i
  obtain ⟨⟨v,y⟩,h⟩ := (a.bijective p).2 (s,i)
  have hv : a.syndrome (spread v) y = s := congrArg Prod.fst h
  have live : a.boundary s u y ≠ 0 := by
    rw [a.evaluate s u hv]
    rcases u.sign (spread v) with e|e <;> simp [e]
  exact ⟨⟨y,live⟩,congrArg Prod.snd h⟩

theorem nonzero : a.boundary s u ≠ 0 := by
  let p : Pivot b := fun _ => Classical.ofNonempty
  obtain ⟨y,_⟩ := (a.decode s u p).2 (fun _ => Classical.ofNonempty)
  intro h
  exact y.prop (congrFun h _)

end Tiling
end AtgCheck.Volume
