import AtgCheck.CompactSplit

/-! An active edge in a six-neighbor row is peeled when no other
active edge uses the same output. Repetitions are counted. -/
noncomputable section
namespace AtgCheck.Compact
open scoped Classical
open Finset
variable {n m d c M t a b : ℕ}

def Exposed (f : Table n m d) (s : Finset (Fin n)) (i : Fin n) (j : Fin d) :=
  i ∈ s ∧ ∀ k ∈ s, ∀ l, f k l = f i j → k=i ∧ l=j

theorem singleton (f : Table n m 6) (s : Finset (Fin n))
    (h : 3*s.card < (nb f s).card) : ∃ i j, Exposed f s i j := by
  let t : Finset (Fin n × Fin 6) := s ×ˢ univ
  let A (y : Fin m) := t.filter fun x => endpoints f x = y
  have total : (∑ y,(A y).card) = 6*s.card := by
    have e := t.sum_fiberwise (endpoints f) (fun _ => (1:ℕ))
    simpa [A,t,mul_comm] using e
  have hit (v) (hv : v ∈ nb f s) : 0 < (A v).card := by
    obtain ⟨i,hi,e⟩ := mem_biUnion.mp hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp e
    exact card_pos.mpr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,mem_univ _⟩,rfl⟩⟩
  obtain ⟨v,one⟩ : ∃ v, (A v).card = 1 := by
    by_contra! no
    have sum : (∑ _v ∈ nb f s, (2:ℕ)) ≤ 6*s.card := by
      rw [← total]
      apply le_trans _ (Finset.sum_le_univ_sum_of_nonneg (s:=nb f s)
        (f:=fun y => (A y).card) (fun _ => Nat.zero_le _))
      exact Finset.sum_le_sum fun y hy => by have := hit y hy;have := no y;omega
    simp only [sum_const,smul_eq_mul] at sum
    omega
  obtain ⟨⟨i,j⟩,eq⟩ := card_eq_one.mp one
  have hi : (i,j) ∈ A v := by rw [eq]; simp
  obtain ⟨mbr,e⟩ := mem_filter.mp hi
  refine ⟨i,j,(mem_product.mp mbr).1,?_⟩
  intro k hk l q
  have mem : (k,l) ∈ A v := mem_filter.mpr ⟨mem_product.mpr ⟨hk,mem_univ _⟩,q.trans e⟩
  simpa only [eq,mem_singleton,Prod.mk.injEq] using mem

def Peels (f : Table n m d) (t : ℕ) :=
  ∀ s : Finset (Fin n), 0 < s.card → s.card ≤ t → ∃ i j, Exposed f s i j

def Matches (f : Table n m d) (s : Finset (Fin n)) (g : Fin n → Fin m) :=
  Set.InjOn g s ∧ ∀ i ∈ s, ∃ j, g i = f i j

/-- Any rule selecting an exposed incidence works, including a
worklist of singletons with stale entries removed. -/
theorem peel [NeZero d] {f : Table n m d} (choice : Finset (Fin n) → Fin n × Fin d)
    (pick : ∀ s : Finset (Fin n), 0 < s.card → s.card ≤ t →
      Exposed f s (choice s).1 (choice s).2)
    (s : Finset (Fin n)) (small : s.card ≤ t) :
    ∃ g, Matches f s g ∧ (s.Nonempty → g (choice s).1 = f (choice s).1 (choice s).2) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ne : s.Nonempty
    · let i := (choice s).1
      let j := (choice s).2
      have step : Exposed f s i j := pick s (card_pos.mpr ne) small
      obtain ⟨g,⟨inj,edge⟩,_⟩ := ih (s.erase i) (erase_ssubset step.1)
        ((card_le_card (erase_subset _ _)).trans small)
      let p := Function.update g i (f i j)
      have row : ∀ k ∈ s, ∃ l, p k = f k l := by
        intro k hk
        by_cases e : k=i
        · exact ⟨j,by rw [e]; simp [p]⟩
        obtain ⟨l,eq⟩ := edge k (mem_erase.mpr ⟨e,hk⟩)
        exact ⟨l,by simpa only [p,Function.update_of_ne e] using eq⟩
      have src (k) (hk : k ∈ s) (eq : p k = f i j) : k=i := by
        obtain ⟨l,hl⟩ := row k hk
        exact (step.2 k hk l (hl.symm.trans eq)).1
      refine ⟨p,⟨?_,row⟩,fun _ => Function.update_self ..⟩
      intro k hk l hl eq
      by_cases ki : k=i
      · rw [ki] at eq
        exact ki.trans (src _ hl (eq.symm.trans (Function.update_self ..))).symm
      by_cases li : l=i
      · rw [li] at eq
        exact (src _ hk (eq.trans (Function.update_self ..))).trans li.symm
      exact inj (mem_erase.mpr ⟨ki,hk⟩) (mem_erase.mpr ⟨li,hl⟩)
        (by simpa only [p,Function.update_of_ne ki,Function.update_of_ne li] using eq)
    rw [not_nonempty_iff_eq_empty.mp ne]
    exact ⟨fun i => f i 0,by simp [Matches]⟩

end AtgCheck.Compact
