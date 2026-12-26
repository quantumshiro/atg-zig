import AtgCheck.AppSegment

/-! Duplication at any family of offsets is again a subgroup code.
A pair of arbitrary endpoints may thus be added to its support. -/
noncomputable section
namespace AtgCheck.Abelian
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical
open Finset
variable {K E C D J X Y : Type} [Field K]


variable {I : Type} {A : I → Type} [Fintype I] [AddCommGroup C] [∀ i, AddCommGroup (A i)]
  [∀ i, Fintype (A i)] (f : ∀ i, C →+ A i) (sep : Separates f) (x : I → E)
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (p : Price K E) (hp : p.d = dist) (v : E)
open scoped Pointwise

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma repeated_iff [Finite J] [Nonempty J] (a : J → E) (s : E) (u w : C) :
    ((symbols f sep x).copies a).sees s u w ↔
      ∀ j i, s = x i + a j → f i u = f i w := by
  rw [Ket.sees_copies]
  constructor
  · exact fun h j i e => (sees_symbols ..).mp (h j (x i) e.symm) i rfl
  intro h j t e
  rw [sees_symbols]
  rintro i rfl
  exact h j i e.symm

abbrev liftSymbols (J : Type) : ∀ i : J × I, C →+ A i.2 := fun i => f i.2

include sep in
omit [Fintype I] [∀ i, Fintype (A i)] in
lemma lift_separates (J : Type) [Nonempty J] : Separates (liftSymbols f J) := by
  intro c d e
  exact sep (funext fun i => congrFun e (Classical.ofNonempty,i))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma lift_sees [Fintype J] [Nonempty J] (a : J → E) (s : E) (u w : C) :
    ((symbols f sep x).copies a).sees s u w ↔
      (symbols (liftSymbols f J) (lift_separates f sep J) (fun i => x i.2 + a i.1)).sees s u w := by
  rw [repeated_iff,sees_symbols]
  simp [Prod.forall,liftSymbols]

variable [Fintype C]

include hp in
lemma copies_segment [Fintype J] [Nonempty J] (a : J → E) :
    p ((((symbols f sep x).copies a).segment v).obj K) =
      p (((symbols f sep x).copies a).obj K) + ‖v‖ * bits C := by
  let R := symbols (liftSymbols f J) (lift_separates f sep J) (fun i => x i.2 + a i.1)
  rw [Ket.price_eq _ p R (lift_sees f sep x a),← segment _ _ _ p hp v]
  apply Ket.price_eq
  intro s c d
  simp_rw [Ket.sees_segment,lift_sees]

abbrev atSet (S : Finset E) (hS : S.Nonempty) : Ket E C :=
  let := hS.to_subtype
  (symbols f sep x).copies (fun j : S => j.val)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype C] in
lemma atSet_iff {S : Finset E} (hS : S.Nonempty) (s : E) (u w : C) :
    (atSet f sep x S hS).sees s u w ↔
      ∀ z ∈ S, ∀ i, s = x i + z → f i u = f i w := by
  let := hS.to_subtype
  rw [atSet,repeated_iff]
  simp only [Subtype.forall]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma starting :
    p ((atSet f sep x {0} (singleton_nonempty _)).obj K) = p ((symbols f sep x).obj K) := by
  apply Ket.price_eq
  intro s u w
  simp [atSet_iff,sees_symbols]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype C] in
lemma shifted {S : Finset E} (hS : S.Nonempty) (a b s : E) (u w : C) :
    (atSet f sep x (S + {a,b}) (hS.add (insert_nonempty ..))).sees s u w ↔
      (((atSet f sep x S hS).segment (b-a)).move a).sees s u w := by
  rw [atSet_iff,Ket.sees_move]
  simp_rw [Ket.sees_segment,atSet_iff]
  constructor
  · intro h t e
    constructor
    · intro z hz i et
      exact h (z+a) (add_mem_add hz (mem_insert_self ..)) i (by rw [← e,et,add_assoc])
    intro r er z hz i et
    exact h (z+b) (add_mem_add hz (mem_insert_of_mem (mem_singleton_self _))) i
      (by rw [← e,← er,et,add_assoc,sub_add_cancel,add_assoc])
  intro h z hz i e
  obtain ⟨q,hq,t,ht,rfl⟩ := mem_add.mp hz
  rcases mem_insert.mp ht with rfl|ht
  · exact (h _ (show x i + q + t = s by rw [e,add_assoc])).1 _ hq i rfl
  obtain rfl := mem_singleton.mp ht
  exact (h _ (show x i + q + (t-a) + a = s by rw [e,add_assoc,sub_add_cancel,add_assoc])).2
    _ rfl _ hq i rfl

include hp in
lemma add_endpoints {S : Finset E} (hS : S.Nonempty) (a b : E) :
    p ((atSet f sep x (S + {a,b}) (hS.add (insert_nonempty ..))).obj K) =
      p ((atSet f sep x S hS).obj K) + dist a b * bits C := by
  rw [Ket.price_eq _ p _ (shifted f sep x hS a b),Ket.move_price _ p hp,dist_eq_norm']
  let := hS.to_subtype
  exact copies_segment f sep x p hp _ (fun i : S => i.val)

end AtgCheck.Abelian
