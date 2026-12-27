import AtgCheck.MotifIndex

/-! Selector equality is imposed at each incidence. Even when a
position sees several words, it can activate at most one ordering. -/
noncomputable section
namespace AtgCheck.Motif.Select
open Finset Tasks
open scoped Classical
variable {I W : Type}

def accepts (code : I ↪ W) (x : Fin 8 → W) (s : Site) (i : I) :=
  ∀ e b, offer e b = s → x e = code i

lemma incident (s : Site) : ∃ e b, offer e b = s := by
  fin_cases s
  · exact ⟨0,false,rfl⟩
  · exact ⟨4,false,rfl⟩
  · exact ⟨0,true,rfl⟩
  · exact ⟨3,false,rfl⟩
  · exact ⟨1,true,rfl⟩
  · exact ⟨3,true,rfl⟩

lemma distinct (code : I ↪ W) (x : Fin 8 → W) (s : Site) (i j : I)
    (a : accepts code x s i) (b : accepts code x s j) : i = j := by
  obtain ⟨e,y,h⟩ := incident s
  exact code.injective ((a e y h).symm.trans (b e y h))

lemma all (code : I ↪ W) (x : Fin 8 → W) (f : Site → I) :
    (∀ s, accepts code x s (f s)) ↔
      (∀ s, f s = f 0) ∧ x = (fun _ => code (f 0)) := by
  constructor
  · intro h
    have q : ∀ s, f s = f 0 := Histogram.six_agree f fun i =>
      code.injective ((h _ i false rfl).symm.trans (h _ i true rfl))
    exact ⟨q,funext fun i => (h _ i false rfl).trans (congrArg _ (q _))⟩
  · rintro ⟨q,rfl⟩ s e b _
    exact congrArg _ (q s).symm

variable [Fintype I]
def raw (code : I ↪ W) (x : Fin 8 → W) (s : Site) (r : I → ℤ) (i : I) :=
  if accepts code x s i then r i else 0

def localValue (code : I ↪ W) (x : Fin 8 → W) (s : Site) (r : I → ℤ) :=
  ∑ i, raw code x s r i

lemma position {J : Type} [Fintype J] (id : I ↪ J)
    (code : I ↪ W) (x : Fin 8 → W) (s : Site) (r : I → ℤ) (h : ∀ i, unit (r i)) :
    Planes.signed (index id (raw code x s r)) 0 = localValue code x s r := by
  apply signed_index
  · intro i
    unfold raw
    split
    · exact h _
    · simp [unit]
  intro a b ha hb
  exact distinct code x s a b (by_contra fun p => ha (if_neg p))
    (by_contra fun p => hb (if_neg p))

variable [Fintype W]

theorem selector (code : I ↪ W) (r : Site → I → ℤ) :
    (∑ x : Fin 8 → W, ∏ s, localValue code x s (r s)) = ∑ i, ∏ s, r s i := by
  simp only [localValue,raw,Fintype.prod_sum,Fintype.prod_ite_zero,all]
  rw [sum_comm]
  have inner (f : Site → I) :
      (∑ x : Fin 8 → W, if (∀ s, f s = f 0) ∧ x = (fun _ => code (f 0))
        then ∏ s, r s (f s) else 0) =
        if ∀ s, f s = f 0 then ∏ s, r s (f s) else 0 := by
    by_cases h : ∀ s, f s = f 0 <;> simp [h]
  simp_rw [inner]
  rw [← sum_filter]
  symm
  refine sum_bij (fun i _ => fun _ => i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    exact mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩
  · intro _ _ _ _ h
    exact congrFun h 0
  · intro f h
    exact ⟨f 0,mem_univ _,(funext (mem_filter.mp h).2).symm⟩

end AtgCheck.Motif.Select
