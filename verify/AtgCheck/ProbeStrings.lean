import AtgCheck.ProbeMoment

/-! A single hardwired table works for every possible final forbidden set on every endpoint. Repeated colors and repeated strings are allowed. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

namespace Masks
variable {D n r d g : ℕ}

abbrev Table (D n : ℕ) := Fin (D^4) → String D n

def crowded (f : Table D n) (s : Finset (Fin D)) :=
  univ.filter (fun i => n ≤ (bits (f i) s).card)

structure Advice (D n : ℕ) where
  table : Table D n
  few : ∀ s : Finset (Fin D), 4*s.card ≤ D → (crowded table s).card < D

def chooseRows (n : ℕ) (s : Finset (Fin D)) (b : Finset (Fin (D^4))) : Finset (Table D n) :=
  Fintype.piFinset fun i => if i ∈ b then many n s else univ

def event (n : ℕ) (s : Finset (Fin D)) :=
  if 4*s.card ≤ D then (univ.powersetCard D).biUnion (chooseRows n s) else ∅

lemma clean (f : Table D n) (h : f ∉ univ.biUnion (event (D:=D) n)) :
    ∀ s : Finset (Fin D), 4*s.card ≤ D → (crowded f s).card < D := by
  intro s hs
  by_contra! large
  obtain ⟨b,sub,eq⟩ := exists_subset_card_eq large
  apply h
  refine mem_biUnion.mpr ⟨s,mem_univ _,?_⟩
  rw [event,if_pos hs]
  refine mem_biUnion.mpr ⟨b,mem_powersetCard.mpr ⟨subset_univ _,eq⟩,?_⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  split
  next hi => exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (sub hi)).2⟩
  exact mem_univ _

lemma size (n : ℕ) (s : Finset (Fin D)) {b : Finset (Fin (D^4))} (eq : b.card = D) :
    (chooseRows n s b).card = (many n s).card^D * (D^(2*n))^(D^4-D) := by
  rw [chooseRows,Fintype.card_piFinset]
  simp only [apply_ite Finset.card,card_univ,String,Fintype.card_fin,Fintype.card_fun]
  rw [prod_ite,prod_const,prod_const,filter_not,filter_mem_eq_inter,univ_inter,
    card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,eq]

lemma count (e : D = 2^r) (s : Finset (Fin D)) :
    2^D*(event (span r) s).card < Fintype.card (Table D (span r)) := by
  have p : 0 < D := by rw [e];positivity
  simp only [Table,String,Fintype.card_fun,Fintype.card_fin,event]
  split
  next hs =>
    have b := card_biUnion_le (s:=univ.powersetCard D) (t:=chooseRows (span r) s)
    have u := sum_le_card_nsmul (univ.powersetCard D) (fun b => (chooseRows (span r) s b).card)
      ((many (span r) s).card^D * (D^(2*span r))^(D^4-D))
      (fun _ h => (size _ _ (mem_powersetCard.mp h).2).le)
    simp only [card_powersetCard,card_univ,Fintype.card_fin,smul_eq_mul] at u
    have z := b.trans (u.trans (Nat.mul_le_mul_right _ (Nat.choose_le_pow (D^4) D)))
    refine (Nat.mul_le_mul_left _ z).trans_lt ?_
    rw [← mul_assoc,← mul_assoc,← mul_pow,← mul_pow]
    have t := Nat.pow_lt_pow_left (failure e hs) p.ne' (n:=D)
    have f := Nat.mul_lt_mul_of_pos_right t (show 0 < (D^(2*span r))^(D^4-D) by positivity)
    rw [← pow_add,Nat.add_sub_of_le (show D ≤ D^4 by simpa using
      (Nat.pow_le_pow_right p (show 1 ≤ 4 by decide)))] at f
    exact f
  simp only [card_empty,mul_zero]
  positivity

theorem exists_advice (e : D = 2^r) : Nonempty (Advice D (span r)) := by
  let B := univ.biUnion (event (span r) (D:=D))
  let m := Fintype.card (Table D (span r))
  have h : 2^D*B.card < 2^D*m := by
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans_lt ?_
    rw [mul_sum]
    have z : ∑ s : Finset (Fin D), 2^D*(event (span r) s).card < ∑ _s : Finset (Fin D), m :=
      sum_lt_sum_of_nonempty univ_nonempty (fun s _ => count e s)
    simpa [Fintype.card_finset] using z
  obtain ⟨f,_,p⟩ := exists_mem_notMem_of_card_lt_card
    (show B.card < (univ : Finset (Table D (span r))).card by
      rw [card_univ]; exact Nat.lt_of_mul_lt_mul_left h)
  exact ⟨⟨f,clean f p⟩⟩

end Masks

end AtgCheck.Probe
