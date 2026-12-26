import AtgCheck.CompactGreedy

/-! Independent choices for the two banks. Partial matching may use
any fixed scan order. The second bank never revisits the first bank. -/
noncomputable section
namespace AtgCheck.Compact
open scoped Classical
open Finset
variable {n m d c M t a b : ℕ}

structure Banks (n m c M : ℕ) where
  main : Table n (10*M+M) (degree c)
  reserve : Table n (2*M+M) 6
  fits : (10*M+M)+(2*M+M) ≤ m
  cap : Capped main (c*degree c)
  limit : Capped reserve (c*6)
  reach : Reaches main (threshold c M) (m/2)
  exposed : Peels reserve (threshold c M)

theorem banks (hc : 0 < c) (size : 128 ≤ m) (vol : M = m/16) (hn : n ≤ c*M) :
    Nonempty (Banks n m c M) := by
  have hm : 0<M := by omega
  obtain ⟨f,large⟩ := primary hc hm hn
  obtain ⟨g,small⟩ := secondary hc hm hn
  obtain ⟨p,left,lf⟩ := split f (by omega) (by unfold degree;positivity) hc hn
  obtain ⟨q,right,rg⟩ := split g (by omega) (by decide) hc hn
  refine ⟨p,q,by omega,left,right,?_,?_⟩
  · intro s hs
    exact lt_of_le_of_lt (by omega : m/2-(threshold c M+1) ≤ 9*M)
      ((large s hs).trans_le (lf s))
  intro s h l
  exact singleton _ _ ((small s h l).trans_le (rg s))

def Adjacent (p : Banks n m c M) (i : Fin n) (j : Fin m) : Prop :=
  (∃ k, j.val = (p.main i k).val) ∨
  (∃ k, j.val = (10*M+M)+(p.reserve i k).val)

def Feasible (A : Fin n → Fin m → Prop) (s : Finset (Fin n)) :=
  ∃ g : Fin n → Fin m, Set.InjOn g s ∧ ∀ i ∈ s, A i (g i)

theorem Banks.join (p : Banks n m c M) (s left : Finset (Fin n)) (g h)
    (u : Scan p.main s left g) (v : Matches p.reserve left h) : Feasible (Adjacent p) s := by
  have fit := p.fits
  let out (i : Fin n) : Fin m :=
    if i ∈ left then ⟨(10*M+M)+(h i).val,by omega⟩ else ⟨(g i).val,by omega⟩
  refine ⟨out,?_,?_⟩
  · intro i hi j hj e
    have eq := congrArg Fin.val e
    unfold out at eq
    split at eq <;> split at eq <;> dsimp only at eq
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

theorem Banks.assign (p : Banks n m c M) (hn : 0<n) (hc : 0<c)
    (s : Finset (Fin n)) (size : s.card ≤ m/2) : Feasible (Adjacent p) s := by
  obtain ⟨left,g,u⟩ := scan p.main (by unfold degree; positivity) s
  have sel (l : Finset (Fin n)) :
      ∃ e : Fin n × Fin 6, 0 < l.card → l.card ≤ threshold c M → Exposed p.reserve l e.1 e.2 := by
    by_cases h : 0 < l.card ∧ l.card ≤ threshold c M
    · obtain ⟨i,j,r⟩ := p.exposed l h.1 h.2
      exact ⟨(i,j),fun _ _ => r⟩
    exact ⟨(⟨0,hn⟩,0),fun a b => False.elim (h ⟨a,b⟩)⟩
  choose pick good using sel
  obtain ⟨h,v,_⟩ := peel pick good left (u.few size p.reach)
  exact p.join s left g h u v

end AtgCheck.Compact
