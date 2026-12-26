import AtgCheck.SparseMatching

/-! The finite certificate checker may use smaller degrees and different
bank sizes than the existence proof. -/
noncomputable section
namespace AtgCheck.Compact
open scoped Classical
open Finset
variable {n m d c M t a b : ℕ}


variable {r k : ℕ}

def Linked (f : Table n a d) (g : Table n b r) (i : Fin n) (j : Fin (a+b)) :=
  (∃ l, j = Fin.castAdd b (f i l)) ∨ (∃ l, j = Fin.natAdd a (g i l))

theorem two_banks [NeZero r] (f : Table n a d) (g : Table n b r)
    (hn : 0<n) (hd : 0<d) (ok : t = k ∨ Reaches f t k) (p : Peels g t)
    (s : Finset (Fin n)) (size : s.card ≤ k) : Feasible (Linked f g) s := by
  obtain ⟨left,x,u⟩ := scan f hd s
  have few : left.card ≤ t := by
    rcases ok with e|h
    · exact (card_le_card u.sub).trans (size.trans_eq e.symm)
    exact u.few size h
  have sel (l : Finset (Fin n)) :
      ∃ e : Fin n × Fin r, 0 < l.card → l.card ≤ t → Exposed g l e.1 e.2 := by
    by_cases h : 0 < l.card ∧ l.card ≤ t
    · obtain ⟨i,j,e⟩ := p l h.1 h.2
      exact ⟨(i,j),fun _ _ => e⟩
    exact ⟨(⟨0,hn⟩,0),fun a b => False.elim (h ⟨a,b⟩)⟩
  choose pick good using sel
  obtain ⟨y,v,_⟩ := peel pick good left few
  let out (i) := if i ∈ left then Fin.natAdd a (y i) else Fin.castAdd b (x i)
  refine ⟨out,?_,?_⟩
  · intro i hi j hj e
    have eq := congrArg Fin.val e
    unfold out at eq
    split at eq <;> split at eq <;> simp only [Fin.val_natAdd,Fin.val_castAdd] at eq
    · exact v.1 (by assumption) (by assumption) (Fin.ext (by omega))
    · omega
    · omega
    exact u.ok.1 (mem_sdiff.mpr ⟨hi,by assumption⟩) (mem_sdiff.mpr ⟨hj,by assumption⟩)
      (Fin.ext eq)
  intro i hi
  by_cases e : i ∈ left
  · obtain ⟨j,eq⟩ := v.2 i e
    exact .inr ⟨j,by simp [out,e,eq]⟩
  obtain ⟨j,eq⟩ := u.ok.2 i (mem_sdiff.mpr ⟨hi,e⟩)
  exact .inl ⟨j,by simp [out,e,eq]⟩

/-- A direct bank also suffices when no reserve edges are stored. -/
theorem direct (f : Table n a d) (hd : 0<d) (ok : Reaches f 0 k)
    (s : Finset (Fin n)) (size : s.card ≤ k) :
    Feasible (fun i j => ∃ l, j = f i l) s := by
  obtain ⟨left,x,u⟩ := scan f hd s
  have none := card_eq_zero.mp (Nat.eq_zero_of_le_zero (u.few size ok))
  exact ⟨x,by simpa only [none,sdiff_empty,Matches] using u.ok⟩

end AtgCheck.Compact
