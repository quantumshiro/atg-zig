import AtgCheck.AppDigits

/-! The integer convention used by Zig. Symbols are packed as integers.
Count the elements with smaller names in the same coset, including
after an arbitrary affine shift. No quotient representatives are needed. -/
noncomputable section
namespace AtgCheck.Abelian
open Finset
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G]

def fiber (L : AddSubgroup G) (x : G) := univ.filter fun y => y - x ∈ L
def earlier (L : AddSubgroup G) (key : G → ℕ) (x : G) :=
  (fiber L x).filter fun y => key y < key x

lemma fiber_card (L : AddSubgroup G) (x : G) : (fiber L x).card = Nat.card L := by
  let e : L ≃ ↥(fiber L x) :=
    { toFun k := ⟨x + k.val,mem_filter.mpr ⟨mem_univ _,by simp⟩⟩
      invFun y := ⟨y.val-x,(mem_filter.mp y.prop).2⟩
      left_inv k := Subtype.ext (by simp)
      right_inv y := Subtype.ext (by simp) }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

lemma fiber_self (L : AddSubgroup G) (x : G) : x ∈ fiber L x := by simp [fiber]

lemma earlier_lt (L : AddSubgroup G) (key : G → ℕ) (x : G) :
    (earlier L key x).card < Nat.card L := by
  rw [← fiber_card L x]
  exact card_lt_card ⟨filter_subset _ _, fun h =>
    lt_irrefl (key x) (mem_filter.mp (h (fiber_self L x))).2⟩

def number (L : AddSubgroup G) (key : G → ℕ) (x : G) : Fin (Nat.card L) :=
  ⟨_,earlier_lt L key x⟩

lemma numbered (L : AddSubgroup G) (key : G → ℕ) (x : G) [Fintype L] :
    (number L key x).val = (univ.filter fun k : L => key (x+k.val) < key x).card := by
  let s := univ.filter fun k : L => key (x+k.val) < key x
  have m : earlier L key x = s.image fun k => x + k.val := by
    ext y
    simp only [earlier,fiber,s,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · exact fun h => ⟨⟨y-x,h.1⟩,by simpa using h.2,by simp⟩
    rintro ⟨k,h,rfl⟩
    exact ⟨by simp,h⟩
  change (earlier L key x).card = _
  rw [m,card_image_of_injective _ (fun k l e => Subtype.ext (add_left_cancel e))]

lemma increasing (L : AddSubgroup G) (key : G → ℕ) {x y : G} (h : x-y ∈ L)
    (lt : key x < key y) : number L key x < number L key y := by
  apply Fin.mk_lt_mk.mpr
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨inK,l⟩ := mem_filter.mp hz
    have e : z-x ∈ L := (mem_filter.mp inK).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by
      rw [← sub_add_sub_cancel z x y]; exact L.add_mem e h⟩,l.trans lt⟩
  intro sub
  have e : x ∈ earlier L key y :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,lt⟩
  exact lt_irrefl (key x) (mem_filter.mp (sub e)).2

lemma number_inj (L : AddSubgroup G) {key : G → ℕ} (inj : Function.Injective key)
    {x y : G} (h : x-y ∈ L) (e : number L key x = number L key y) : x = y := by
  rcases lt_trichotomy (key x) (key y) with a|a|a
  · exact ((increasing L key h a).ne e).elim
  · exact inj a
  exact ((increasing L key (by simpa using L.neg_mem h) a).ne e.symm).elim

variable {I C : Type} [Fintype I] [AddCommGroup C] {A : I → Type}
  [∀ i, AddCommGroup (A i)] [∀ i, Fintype (A i)]
  (f : ∀ i, C →+ A i) (o : I → ℕ) (key : ∀ i, A i → ℕ)
  (inj : ∀ i, Function.Injective (key i)) (z : ∀ i, A i)

def indexDigit (x : C) (i : I) :=
  number (Digit f o i) (key i) (z i + f i x)

include inj in
theorem prefix_decode (x y : C) (j : I)
    (h : ∀ i, o i ≤ o j → indexDigit f o key z x i = indexDigit f o key z y i) :
    z j + f j x = z j + f j y := by
  by_contra bad
  let t := univ.filter fun i => o i ≤ o j ∧ f i x ≠ f i y
  have ne : t.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,le_rfl,fun e => bad (by rw [e])⟩⟩
  obtain ⟨i,hi,m⟩ := exists_min_image t o ne
  obtain ⟨_,le,no⟩ := mem_filter.mp hi
  apply no
  apply add_left_cancel (a := z i)
  apply number_inj _ (inj i) _ (h i le)
  rw [add_sub_add_left_eq_sub]
  refine (inc_iff f).mpr ⟨x-y,(ker_eq f).mpr ?_,map_sub _ _ _⟩
  intro k hk
  rw [map_sub,sub_eq_zero]
  have lt := (before_mem o).mp hk
  exact by_contra fun e => lt.not_ge (m k (mem_filter.mpr ⟨mem_univ _,lt.le.trans le,e⟩))

include inj in
theorem index_digits [Finite C] (ord : Function.Injective o) (sep : Separates f) :
    Function.Bijective (indexDigit f o key z) := by
  let := Fintype.ofFinite C
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro x y e
    exact sep (funext fun i =>
      add_left_cancel (prefix_decode f o key inj z x y i (fun j _ => congrFun e j)))
  rw [Fintype.card_pi,← Nat.card_eq_fintype_card]
  simp_rw [Fintype.card_fin]
  rw [← prefix_product f o ord (initial_univ o)]
  exact (size_full f sep).symm

end AtgCheck.Abelian
