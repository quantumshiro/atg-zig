import AtgCheck.AppProjection

/-! Lemma A.4. A digit depends on a single symbol. For a fixed projection order
its alphabet is the image of the preceding kernel. Its elements index any
coset by subtracting a common representative. -/
noncomputable section
namespace AtgCheck.Abelian
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Finset
variable {C I : Type} {A : I → Type} [AddCommGroup C] [∀ i, AddCommGroup (A i)]

variable (f : ∀ i, C →+ A i)

variable [Fintype I] (o : I → ℕ)

def before (j : I) := univ.filter fun i => o i < o j
def Initial (S : Finset I) := ∀ j ∈ S, before o j ⊆ S

lemma before_mem {i j : I} : i ∈ before o j ↔ o i < o j := by simp [before]

lemma initial_univ : Initial o univ := fun _ _ => subset_univ _

abbrev Digit (j : I) := Increment f (before o j) j

def representative {G : Type} [AddCommGroup G] (K : AddSubgroup G) (x : G) : G :=
  (QuotientAddGroup.mk'_surjective K ((QuotientAddGroup.mk' K) x)).choose

def position {G : Type} [AddCommGroup G] (K : AddSubgroup G) (x : G) : K :=
  ⟨x - representative K x, by
    rw [← QuotientAddGroup.eq_zero_iff,← QuotientAddGroup.mk'_apply,map_sub,sub_eq_zero]
    exact (QuotientAddGroup.mk'_surjective K ((QuotientAddGroup.mk' K) x)).choose_spec.symm⟩

lemma position_inj {G : Type} [AddCommGroup G] (K : AddSubgroup G)
    {x y : G} (h : x-y ∈ K) (e : position K x = position K y) : x = y := by
  rw [← QuotientAddGroup.eq_zero_iff,← QuotientAddGroup.mk'_apply,map_sub,sub_eq_zero] at h
  have r : representative K x = representative K y :=
    congrArg (fun z => (QuotientAddGroup.mk'_surjective K z).choose) h
  have v : x - representative K x = y - representative K y := congrArg Subtype.val e
  rw [r] at v
  exact sub_left_inj.mp v

def encode (c : C) (i : I) : Digit f o i := position (Digit f o i) (f i c)

theorem recover_symbol (x y : C) (j : I) (digits : ∀ i, o i ≤ o j → encode f o x i = encode f o y i) :
    f j x = f j y := by
  by_contra bad
  let t := univ.filter fun i => o i ≤ o j ∧ f i x ≠ f i y
  have ne : t.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ _, le_rfl, bad⟩⟩
  obtain ⟨k,hk,least⟩ := exists_min_image t o ne
  obtain ⟨_,le,no⟩ := mem_filter.mp hk
  apply no
  apply position_inj (Digit f o k) _ (digits k le)
  refine (inc_iff f).mpr ⟨x-y,(ker_eq f).mpr ?_, map_sub _ _ _⟩
  intro i hi
  rw [map_sub,sub_eq_zero]
  have lt := (before_mem o).mp hi
  exact by_contra fun e => lt.not_ge (least i (mem_filter.mpr ⟨mem_univ _,lt.le.trans le,e⟩))

lemma initial_step (inj : Function.Injective o) {S : Finset I} (h : Initial o S)
    (j : I) (hj : j ∈ S) (maximal : ∀ i ∈ S, o i ≤ o j) :
    S.erase j = before o j ∧ Initial o (S.erase j) := by
  have eq : S.erase j = before o j := by
    ext i
    rw [mem_erase, before_mem]
    refine ⟨fun e => (maximal i e.2).lt_of_ne (inj.ne e.1), fun e =>
      ⟨inj.ne_iff.mp e.ne,h j hj ((before_mem o).mpr e)⟩⟩
  refine ⟨eq,?_⟩
  rw [eq]
  exact fun i hi k hk => (before_mem o).mpr (lt_trans ((before_mem o).mp hk) ((before_mem o).mp hi))

variable [Finite C]

lemma prefix_product (inj : Function.Injective o) {S : Finset I} (h : Initial o S) :
    size f S = ∏ j ∈ S, Nat.card (Digit f o j) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨j,hj,m⟩ := exists_max_image S o ne
      obtain ⟨e,st⟩ := initial_step o inj h j hj m
      have step := ih _ (erase_ssubset hj) st
      calc
        _ = size f (S.erase j) * Nat.card (Increment f (S.erase j) j) := by
          rw [← size_insert, insert_erase hj]
        _ = _ := by rw [step, e, mul_comm,← prod_erase_mul _ _ hj, e,mul_comm]
    rw [not_nonempty_iff_eq_empty.mp ne,size_empty,prod_empty]

theorem digits (inj : Function.Injective o) (sep : Separates f) :
    Function.Bijective (encode f o) := by
  let := Fintype.ofFinite C
  let (j : I) := @Fintype.ofFinite (Digit f o j) (inc_finite f _ _)
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro x y e
    exact sep (funext fun i => recover_symbol f o x y i (fun j _ => congrFun e j))
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_pi,
    ← prefix_product f o inj (initial_univ o)]
  exact (size_full f sep).symm

theorem radix (j : I) :
    size f (insert j (before o j)) = size f (before o j) * Nat.card (Digit f o j) :=
  size_insert f _ _

end AtgCheck.Abelian
