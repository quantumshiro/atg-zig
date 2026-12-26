import AtgCheck.ProbeOffsets

/-! An exact execution invariant for increasing tile order. Previous counters are recovered from the final coloring by restricting to smaller indices. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

namespace Colors
variable {D K L : ℕ} {B R : Type} [Fintype R] [NeZero D]

omit [Fintype R] [NeZero D] in
lemma unchanged (f : R → B) (b : B) (c : R → Fin D) (s : Finset R) (K : ℕ) {i : R}
    (absent : i ∉ s) (a : Fin D) : full f b (Function.update c i a) s K = full f b c s K := by
  unfold full
  apply filter_congr
  intro u _
  have e : slot f b (Function.update c i a) u s = slot f b c u s := by
    exact filter_congr fun j hj => by
      rw [Function.update_of_ne (show j ≠ i by intro h;exact absent (h ▸ hj))]
  rw [e]

variable [LinearOrder R]
section
local instance (priority := high) recEq : DecidableEq R := fun _ _ => Classical.propDecidable _

omit [Fintype R] in
lemma snapshot (f g : R → B) (p : Pick R D) (K : ℕ) (l : List R)
    (h : l.Nodup) (order : l.Pairwise (· ≥ ·)) (i : R) (hi : i ∈ l) :
    let c := assign f g p K l
    let s := l.toFinset.filter (· < i)
    c i = p.get i (full f (f i) c s K) (full g (g i) c s K) := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    obtain ⟨u,a⟩ := List.nodup_cons.mp h
    obtain ⟨v,b⟩ := List.pairwise_cons.mp order
    have away : j ∉ l.toFinset := by simpa using u
    have earlier (x) (hx : x ∈ l) : x < j := lt_of_le_of_ne (v _ hx)
      (by intro e;exact u (e ▸ hx))
    rcases List.mem_cons.mp hi with rfl|w
    · have e : l.toFinset.filter (· < i) = l.toFinset :=
        filter_eq_self.mpr (fun x hx => earlier _ (List.mem_toFinset.mp hx))
      dsimp only
      rw [List.toFinset_cons,filter_insert,if_neg (lt_irrefl _),e,assign,
        Function.update_self,unchanged _ _ _ _ _ away,unchanged _ _ _ _ _ away]
    · have y := earlier i w
      have z : j ∉ l.toFinset.filter (· < i) := fun h => away ((filter_subset _ _) h)
      dsimp only
      rw [List.toFinset_cons,filter_insert,if_neg y.not_gt,assign,
        Function.update_of_ne y.ne,unchanged _ _ _ _ _ z,unchanged _ _ _ _ _ z]
      exact ih a b w

def done (i : R) := univ.filter (· < i)
def veto (f : R → B) (c : R → Fin D) (K : ℕ) (i : R) := full f (f i) c (done i) K

lemma step (f g : R → B) (p : Pick R D) (K : ℕ) (i : R) :
    let c := paint f g p K
    c i = p.get i (veto f c K i) (veto g c K i) := by
  simpa [veto,done,paint] using snapshot f g p K _
    (sort_nodup (univ : Finset R) (· ≥ ·)) (pairwise_sort ..) i (by simp)

end

omit [NeZero D] in
lemma final (f : R → B) (c : R → Fin D) (K : ℕ) (i : R) :
    veto f c K i ⊆ full f (f i) c univ K := by
  intro u hu
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2.trans
    (card_le_card (filter_subset_filter _ (subset_univ _)))⟩

omit [NeZero D] in
lemma offset (f : R → B) (c : R → Fin D) (i : R) :
    before f c i = slot f (f i) c (c i) (done i) := by
  simp [before,slot,done,filter_filter,and_comm]

end Colors

end AtgCheck.Probe
