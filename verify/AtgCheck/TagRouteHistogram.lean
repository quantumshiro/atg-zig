import AtgCheck.TagRouteEncoding

/-! Every ordered word contributes exactly once. A record of counts determines every additive quantity, while products of the local signed tables remain inside each fiber. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Histogram
variable [Fintype I] [Fintype J]

def counts (w : J → I) : I → ℕ := fun i => (univ.filter (w · = i)).card

def collect {R : Type} [AddCommMonoid R] (h : I → ℕ) (f : I → R) := ∑ i, h i • f i

lemma total {R : Type} [AddCommMonoid R] (w : J → I) (f : I → R) :
    collect (counts w) f = ∑ j, f (w j) := by
  rw [← sum_fiberwise univ w (fun j => f (w j)),collect]
  refine sum_congr rfl fun i _ => ?_
  exact (sum_const _).symm.trans (sum_congr rfl fun j hj =>
    congrArg f (mem_filter.mp hj).2.symm)

lemma size (w : J → I) : ∑ i, counts w i = Fintype.card J := by
  simpa [collect] using total w (fun _ => (1:ℕ))

omit [Fintype I] in
lemma bounded (w : J → I) (i : I) : counts w i ≤ Fintype.card J :=
  card_le_univ _

def domain (J I : Type) [Fintype J] [Fintype I] :=
  (univ : Finset (J → I)).image counts

lemma domain_bound :
    (domain J I).card ≤ (Fintype.card J+1)^Fintype.card I := by
  let code (w : J → I) (i : I) : Fin (Fintype.card J+1) :=
    ⟨counts w i,Nat.lt_succ_of_le (bounded ..)⟩
  let read (y : I → Fin (Fintype.card J+1)) := fun i => (y i).val
  have e : domain J I ⊆ univ.image read := by
    intro u hu
    obtain ⟨w,_,rfl⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨code w,mem_univ _,rfl⟩
  exact (card_le_card e).trans (card_image_le.trans (by simp))

def inside (f : J → I → ℚ) (h : I → ℕ) :=
  ∑ w ∈ (univ : Finset (J → I)).filter (counts · = h), ∏ j, f j (w j)

omit [Fintype J] in
lemma powers (s : Finset J) (f : J → ℤ) :
    (∏ j ∈ s, (2:ℚ)^f j) = 2^(∑ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [prod_insert hi,sum_insert hi,ih,zpow_add₀ (by norm_num)]

lemma expand (d : I → ℤ) (f : J → I → ℚ) :
    (∏ j, ∑ i, (2:ℚ)^d i*f j i) =
      ∑ h ∈ domain J I, (2:ℚ)^collect h d * inside f h := by
  rw [Fintype.prod_sum,← sum_fiberwise_of_maps_to (t:=domain J I)
    (g:=@counts I J _) (fun _ hi => mem_image_of_mem _ hi) (fun x => ∏ i, (2:ℚ)^d (x i)*f i (x i))]
  refine sum_congr rfl fun h _ => ?_
  rw [inside,mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [prod_mul_distrib,← (mem_filter.mp hw).2,total,powers]

end Histogram

end AtgCheck.TagRoute
