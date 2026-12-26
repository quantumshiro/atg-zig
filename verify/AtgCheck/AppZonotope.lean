import AtgCheck.AppRepeat

/-! Corollary A.3. The support profile of a Minkowski sum of segments
determines the cost. Redundant endpoint sums can be removed, including
when the hull has empty interior. -/
noncomputable section
namespace AtgCheck.Abelian
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical
open Finset
variable {K E C D J X Y : Type} [Field K]


lemma image_elim [Fintype X] [Fintype Y] (a : X → E) (b : Y → E) :
    univ.image (Sum.elim a b) = univ.image a ∪ univ.image b := by
  ext z
  simp [Sum.exists]

lemma image_finset (S : Finset X) (a : X → E) :
    univ.image (fun i : S => a i.val) = S.image a := by
  ext z
  simp [Subtype.exists]

variable {I : Type} {A : I → Type} [Fintype I] [AddCommGroup C] [∀ i, AddCommGroup (A i)]
  [∀ i, Fintype (A i)] (f : ∀ i, C →+ A i) (sep : Separates f) (x : I → E)
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (p : Price K E) (hp : p.d = dist) (v : E)
open DiagonalPrice
open scoped RealInnerProductSpace Pointwise

lemma negligible {S T : Finset E} (hs : S.Nonempty) (ht : T.Nonempty)
    (h : ∀ g, support S hs g ≤ support T ht g) :
    W (T ∪ S) = W T := by
  refine le_antisymm (W_le_support (ht.mono subset_union_left) ht ?_) (W_mono subset_union_left)
  intro g
  apply sup'_le
  intro z hz
  rcases mem_union.mp hz with t|s
  · exact le_sup' (fun y => ⟪g,y⟫) t
  exact (le_sup' (fun y => ⟪g,y⟫) s).trans (h g)

variable [Fintype C]

include hp in
lemma harmless [Infinite K] {S T : Finset E} (hs : S.Nonempty) (ht : T.Nonempty)
    (h : ∀ g, support S hs g ≤ support T ht g) :
    p ((atSet f sep x S hs).obj K) ≤ p ((atSet f sep x T ht).obj K) := by
  let := ht.to_subtype
  let a (i : I) (k : T) := x i + k.val
  let b (i : I) (k : S) := x i + k.val
  have cost (i : I) : p.width (Sum.elim (a i) (b i)) - p.width (a i) = 0 := by
    have ta : univ.image (a i) = T.image (x i + ·) := image_finset T _
    have tb : univ.image (b i) = S.image (x i + ·) := image_finset S _
    rw [width p hp,width p hp,image_elim,ta,tb,← image_union,W_translate,W_translate,
      negligible hs ht h,sub_self]
  apply le_trans (Ket.batch (D := A) (atSet f sep x T ht) _ p a b (fun i => f i) univ ?_ ?_)
  · simp [cost]
  · intro i _ k u w e
    exact (atSet_iff ..).mp e _ k.prop i rfl
  intro t u w _ votes
  rw [atSet_iff]
  exact fun z hz i e => votes i (mem_univ _) ⟨z,hz⟩ e

include hp in
lemma support_price {S T : Finset E} (hs : S.Nonempty) (ht : T.Nonempty)
    (h : ∀ g, support S hs g = support T ht g) :
    p ((atSet f sep x S hs).obj K) = p ((atSet f sep x T ht).obj K) := by
  let σ := algebraMap K (AlgebraicClosure K)
  obtain ⟨q,e⟩ := extend_field σ p
  have hd := (extended_d σ p q e).trans hp
  rw [← e,← e,Ket.extended,Ket.extended]
  exact le_antisymm (harmless _ _ _ _ hd _ _ fun g => (h g).le)
    (harmless _ _ _ _ hd _ _ fun g => (h g).ge)

include hp in
lemma endpoint_sums (a b : J → E) (s : Finset J) :
    ∃ S : Finset E, ∃ hs : S.Nonempty,
    (∀ g, support S hs g = ∑ i ∈ s, max ⟪g,a i⟫ ⟪g,b i⟫) ∧
    p ((atSet f sep x S hs).obj K) = p ((symbols f sep x).obj K) + W S * bits C := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨{0},singleton_nonempty _,fun g => ?_,?_⟩
    · simp [support]
    simp [starting]
  | @insert i s hi ih =>
    obtain ⟨S,hs,profile,cost⟩ := ih
    refine ⟨S + {a i,b i},hs.add (insert_nonempty ..),fun g => ?_,?_⟩
    · rw [support_add S _ hs (insert_nonempty ..), profile,sum_insert hi,add_comm]
      simp [support,sup'_insert (singleton_nonempty _)]
    rw [add_endpoints f sep x p hp hs,cost,W_add hs (insert_nonempty ..),W_pair]
    ring

/- A support-function criterion works for vertices alone and also for
any finite set with the same convex hull. The empty sum is allowed. -/
include hp in
theorem zonotope [Fintype J] [Nonempty J] (u : J → E) (a b : X → E) (s : Finset X)
    (profile : ∀ g, support (univ.image u) (univ_nonempty.image _) g =
      ∑ i ∈ s, max ⟪g,a i⟫ ⟪g,b i⟫) :
    p (((symbols f sep x).copies u).obj K) =
      p ((symbols f sep x).obj K) + W (univ.image u) * bits C := by
  obtain ⟨S,hs,h,cost⟩ := endpoint_sums f sep x p hp a b s
  have same (g) := (profile g).trans (h g).symm
  have ne : (univ.image u).Nonempty := univ_nonempty.image _
  have eq : W (univ.image u) = W S :=
    le_antisymm (W_le_support ne hs fun g => (same g).le) (W_le_support hs ne fun g => (same g).ge)
  rw [eq,← cost,← support_price f sep x p hp ne hs same]
  apply Ket.price_eq
  intro t c d
  simp [repeated_iff]

end AtgCheck.Abelian
