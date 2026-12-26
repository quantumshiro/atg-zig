import AtgCheck.RouteReset

/-! Counting exceptions without enumerating the alphabet. The read
bound is obtained by injecting boundary points into four strips. At
a reset, fixing the lower digit determines a single possible bad bin. -/
noncomputable section
namespace AtgCheck.Route.Radix
open scoped Classical
open Finset
variable {D : Radix} (a x y : D.Label) (z w : Fin D.u) (l k : ℤ)

abbrev ReadBad (a : D.Label) (l : ℤ) := {x : D.Label // ¬ Regular a l x}
abbrev ResetBad (a : D.Label) := {x : D.Label // ambiguous a x}

def lowerEnd (l : ℤ) : Prop :=
  integer (shifted a x) < lo a (shifted a x) + D.margin l

def distance (l : ℤ) :=
  if lowerEnd a x l then integer (shifted a x) - lo a (shifted a x)
  else hi a (shifted a x) - 1 - integer (shifted a x)

lemma close (b : ¬ Regular a l x) :
    0 ≤ distance a x l ∧ distance a x l < D.margin l := by
  obtain ⟨left,right⟩ := inside a (shifted a x)
  unfold Regular at b
  unfold distance lowerEnd
  split <;> omega

def marker (a : D.Label) (l : ℤ) (p : ReadBad a l) :
    Fin D.v × Bool × Bool × Fin (D.margin l) :=
  (p.1.2,decide (integer (shifted a p.1) < integer a.1),decide (lowerEnd a p.1 l),
    digit _ (close a p.1 l p.2))

lemma marker_injective : Function.Injective (marker a l) := by
  intro p q h
  unfold marker at h
  obtain ⟨secondEq,rest⟩ := Prod.mk.inj h
  obtain ⟨sideEq,tail⟩ := Prod.mk.inj rest
  obtain ⟨lowerEq,distEq⟩ := Prod.mk.inj tail
  apply Subtype.ext
  refine Prod.ext (shifted_inj a _ _ (eq ?_)) secondEq
  have sEq : (integer (shifted a p.1) < integer a.1 ↔
      integer (shifted a q.1) < integer a.1) := by simpa using sideEq
  have lEq : lowerEnd a p.1 l ↔ lowerEnd a q.1 l := by simpa using lowerEq
  have dEq := congrArg integer distEq
  simp only [val_digit,distance,lo,hi,sEq,lEq] at dEq
  split_ifs at dEq <;> omega

theorem read_count : Fintype.card (ReadBad a l) ≤ 4 * D.margin l * D.v := by
  apply (Fintype.card_le_of_injective _ (marker_injective a l)).trans
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  exact le_of_eq (by ring)

lemma threshold_unique {r t : Fin D.h} (h : base r < k ∧ k < base r + D.w)
    (g : base t < k ∧ k < base t + D.w) : r = t := by
  have step (i j : Fin D.h) (lt : integer i < integer j) :
      base i + D.w ≤ base j := by
    unfold base
    have one : integer i + 1 ≤ integer j := by omega
    linarith only [mul_le_mul_of_nonneg_right one (show 0 ≤ (D.w:ℤ) by positivity)]
  apply eq
  rcases lt_trichotomy (integer r) (integer t) with lt|e|gt
  · linarith only [step _ _ lt,g.1,h.2]
  · exact e
  linarith only [step _ _ gt,h.1,g.2]

lemma reset_injective : Function.Injective
    (fun p : ResetBad a => (p.1.1,low p.1.2)) := by
  intro p q h
  obtain ⟨first,last⟩ := Prod.mk.inj h
  apply Subtype.ext
  refine Prod.ext first (full_second ?_ last)
  have same : shifted a p.1 = shifted a q.1 :=
    congrArg (fun i => plus i (integer a.1) ⟨(range _).1,(range _).2.le⟩) first
  apply threshold_unique (threshold a (shifted a q.1)) _ q.2
  rw [← same]
  exact p.2

theorem reset_count : Fintype.card (ResetBad a) ≤ D.u * D.w := by
  simpa using Fintype.card_le_of_injective _ (reset_injective a)

lemma read_small (h : D.v = 1) : Fintype.card (ReadBad a l) = 0 := by
  have : IsEmpty (ReadBad a l) := ⟨fun x => x.2 (Or.inl h)⟩
  exact Fintype.card_eq_zero

lemma reset_small (h : D.w = 1) : Fintype.card (ResetBad a) = 0 := by
  have : IsEmpty (ResetBad a) := by
    refine ⟨fun x => ?_⟩
    have b := x.2
    unfold ambiguous at b
    omega
  exact Fintype.card_eq_zero

theorem read_fraction : Fintype.card (ReadBad a l) * D.u ≤
    40 * (1+l.natAbs) * D.v * D.order := by
  refine (Nat.mul_le_mul_right _ (read_count a l)).trans ?_
  unfold margin order
  exact le_of_eq (by ring)

theorem reset_fraction : Fintype.card (ResetBad a) * D.h ≤ D.order := by
  refine (Nat.mul_le_mul_right _ (reset_count a)).trans ?_
  unfold order v
  exact le_of_eq (by ring)

end AtgCheck.Route.Radix
