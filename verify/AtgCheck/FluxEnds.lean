import AtgCheck.FluxWords

/-! The two endpoint preparations of the replicated boundary tensor.
Only one of them uses the approximation. -/
noncomputable section
namespace AtgCheck.Flux
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology

variable {I S U E K : Type} {D : I → Type}
variable (o : I → S) (x : S → E) (v : U → E) (u₀ : U)

abbrev atSites (o : I → S) (D : I → Type) (x : S → E) : Layout E (Rep U o D) :=
  legs (Packet o D) (fun j => x j.2)

abbrev atPoles (o : I → S) (D : I → Type) (v : U → E) : Layout E (Rep U o D) :=
  legs (Packet o D) (fun j => v j.1)

lemma read_local : (atSites o D x).Local (legs D (x ∘ o)) (read o u₀) :=
  fun _ _ _ h i e => congrFun (h (u₀,o i) e) ⟨i,rfl⟩

lemma spread_local : (legs D (x ∘ o)).Local (atSites (U := U) o D x) (spread o U) := by
  intro a y z e j loc
  funext i
  exact e i.val (by simpa [i.prop] using loc)

lemma read_at (u : U) : (atPoles o D v).At (v u) (read o u) :=
  fun _ _ h => funext fun i => congrFun (h (u,o i) rfl) ⟨i,rfl⟩

variable [Field K] [Fintype I] [Fintype S] [Fintype U] [∀ i, Fintype (D i)]

lemma unpriced_copy (b : Word D → K) :
    (tensorObj (legs D (x ∘ o)) b).Res
      (tensorObj (atSites o D x) (duplicate o u₀ b)) := by
  refine res_mask (read_local o x u₀) (Layout.pure_eq (atSites o D x).local_id
    ((spread_local o x).comp (read_local o x u₀))) ?_
  intro w
  simp [duplicate]

lemma exact_supply (b : Word D → K) [Nonempty (Codes b)] :
    (Raw.label K v (Codes b)).obj.Res
      (tensorObj (atPoles o D v) (duplicate o u₀ b)) := by
  let M := atPoles o D v
  let pick (x : Word D) : Codes b :=
    if h : b x ≠ 0 then ⟨x,h⟩ else Classical.arbitrary _
  let decode (w : Rep U o D) (u : U) := pick (read o u w)
  let fix (w : Rep U o D) : Rep U o D := fun j i => (decode w j.1).val i.val
  have hd : M.Local (Layout.shared v (Codes b)) decode := by
    intro a w z eq u loc
    subst a
    exact congrArg pick (read_at o v u w z eq)
  have hf : M.Local M fix := by
    intro a w z eq j loc
    exact funext fun i => congrFun (congrArg Subtype.val (hd a eq j.1 loc)) i.val
  have hs : M.At (v u₀) (fun w => b (read o u₀ w)) :=
    fun _ _ h => congrArg b (read_at o v u₀ _ _ h)
  have heq : M.Pure (fun w => if w = fix w then (1:K) else 0) :=
    Layout.pure_eq M.local_id hf
  refine res_mask (x := shared _ _ K) hd (heq.mul hs.pure) ?_
  intro w
  by_cases eq : w = spread o U (read o u₀ w)
  · have same := (repeat_eq o _ _).mp eq
    rw [duplicate,if_pos eq]
    by_cases live : b (read o u₀ w) ≠ 0
    · have full (u) : (decode w u).val = read o u₀ w := by simp [decode,same u,pick,live]
      have ok : w = fix w := by
        refine eq.trans ?_
        funext j i
        exact (congrFun (full j.1) i.val).symm
      have h : ∀ u v, decode w u = decode w v :=
        fun u v => Subtype.ext ((full u).trans (full v).symm)
      rw [shared,if_pos h,if_pos ok,one_mul,one_mul]
    rw [not_ne_iff.mp live,mul_zero,mul_zero]
  rw [duplicate,if_neg eq,shared]
  split
  · rename_i h
    have ne : w ≠ fix w := by
      intro he
      apply eq
      apply (repeat_eq o _ _).mpr
      intro u
      rw [he]
      exact congrArg Subtype.val (h u u₀)
    rw [if_neg ne,zero_mul,mul_zero]
  rw [zero_mul]

end AtgCheck.Flux
