import AtgCheck.IslandRamHalt

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! A single guess, stored once. Executing the mask test forces every
unused low bit and every explicit message pad to zero. -/

def Has (m : Mem) : Inv := fun s => s.mem = m
namespace Padding
variable {b : ℕ}

abbrev Allowed (b bad : ℕ) := {x : Fin (2^b) // x.val &&& bad = 0}

def suffix (bad : ℕ) := if bad = 0 then 1 else 3

def mask (addr bad : ℕ) : Code :=
  if bad = 0 then [] else [.act (.band addr),.branch 1,.reject]

def write (atWord addr bad : ℕ) : Code :=
  .guess :: .act (.store atWord) :: mask addr bad

def choice {bad : ℕ} (x : Allowed b bad) : Tape := x.1.val :: zeros (suffix bad)

lemma masked {s : State} {addr bad : ℕ} {k : Code} {t : Tape}
    (h : s.mem addr = bad) (hn : bad ≠ 0) :
    run b s (mask addr bad ++ k) (0::0::t) =
      if s.acc &&& bad = 0 then run b (s.put (s.acc &&& bad)) k t else 0 := by
  rw [mask,if_neg hn,List.cons_append,List.cons_append,List.cons_append,List.nil_append,
    run,if_pos rfl,show s.weight (.band addr) = 1 from rfl,one_mul,run,if_pos rfl,State.update,h]
  by_cases e : s.acc &&& bad = 0
  · rw [if_pos e,jump,if_pos (show (s.put (s.acc &&& bad)).acc = 0 from e)]
    rfl
  rw [if_neg e,jump,if_neg (show (s.put (s.acc &&& bad)).acc ≠ 0 from e),reject]

lemma begins {s : State} {addr bad : ℕ} {k : Code} {g : Tape} (hn : bad ≠ 0)
    (ok : run b s (mask addr bad ++ k) g ≠ 0) : ∃ t, g = 0::0::t := by
  rw [mask,if_neg hn,List.cons_append,List.cons_append,List.cons_append,List.nil_append] at ok
  cases g with
  | nil => exact (ok rfl).elim
  | cons x g =>
    rw [run] at ok
    split at ok
    · rename_i h
      subst x
      cases g with
      | nil => simp [run] at ok
      | cons y t =>
        rw [run] at ok
        split at ok
        · rename_i e
          subst y
          exact ⟨t,rfl⟩
        simp at ok
    exact (ok rfl).elim

variable {atWord addr bad : ℕ} {m : Mem}

lemma first {s : State} {k : Code} {g : Tape}
    (ok : run b s (write atWord addr bad ++ k) g ≠ 0) :
    ∃ (x : Fin (2^b)) (t : Tape), g = x.val :: 0 :: t := by
  cases g with
  | nil => exact (ok rfl).elim
  | cons x g =>
    rw [write,List.cons_append,run] at ok
    split at ok
    · rename_i lt
      cases g with
      | nil => exact (ok rfl).elim
      | cons y g =>
        rw [List.cons_append,run] at ok
        split at ok
        · rename_i h
          subst y
          exact ⟨⟨x,lt⟩,g,rfl⟩
        exact (ok rfl).elim
    exact (ok rfl).elim

lemma stored {s : State} {k : Code} {t : Tape} (x : Fin (2^b)) :
    run b s (write atWord addr bad ++ k) (x.val::0::t) =
      run b ⟨x.val,Function.update s.mem atWord x.val⟩ (mask addr bad ++ k) t := by
  rw [write,List.cons_append,List.cons_append,run,if_pos x.isLt,run,if_pos rfl,
    show (s.put x.val).weight (.store atWord) = 1 from rfl,one_mul]
  rfl

theorem exact (b : ℕ) (h : bad ≠ 0 → addr ≠ atWord ∧ m addr = bad) :
    Exact b (write atWord addr bad) (choice (b:=b) (bad:=bad))
      (fun _ => 1) (Has m) (fun x => Has (Function.update m atWord x.1.val)) := by
  constructor
  · intro x v h
    rcases List.mem_cons.mp h with rfl | h
    · exact x.1.isLt
    exact Exact.zeros_fit b _ _ h
  · rintro ⟨p,hp⟩ ⟨q,hq⟩ t u e
    rw [choice,choice,List.cons_append,List.cons_append,List.cons.injEq] at e
    obtain ⟨f,y⟩ := e
    exact ⟨Subtype.ext (Fin.ext f),List.append_cancel_left y⟩
  · intro s hs x
    change s.mem = m at hs
    let v : State := ⟨x.1.val,Function.update s.mem atWord x.1.val⟩
    by_cases hn : bad = 0
    · refine ⟨v,by simp [Has,v,hs],?_⟩
      intro k t
      rw [one_mul,choice,List.cons_append,suffix,if_pos hn,zeros_cons,List.cons_append,
        stored,mask,if_pos hn]
      rfl
    have he : v.mem addr = bad := by
      simpa [v,Function.update_of_ne (h hn).1,hs] using (h hn).2
    refine ⟨v.put (v.acc &&& bad),by simp [Has,v,State.put,hs],?_⟩
    intro k t
    rw [one_mul,choice,List.cons_append,suffix,if_neg hn,zeros_cons,List.cons_append,stored]
    exact (masked he hn).trans (if_pos x.2)
  · intro s hs k g ok
    change s.mem = m at hs
    obtain ⟨x,t,rfl⟩ := first ok
    rw [stored] at ok
    by_cases hn : bad = 0
    · refine ⟨⟨x,by simp [hn]⟩,t,?_⟩
      rw [choice,suffix,if_pos hn]
      rfl
    obtain ⟨u,rfl⟩ := begins hn ok
    have he : (Function.update s.mem atWord x.val) addr = bad := by
      rw [Function.update_of_ne (h hn).1,hs,(h hn).2]
    have hp : x.val &&& bad = 0 := by
      rw [masked (addr:=addr) he hn] at ok
      split at ok
      · assumption
      contradiction
    exact ⟨⟨x,hp⟩,u,by rw [choice,suffix,if_neg hn];rfl⟩

end Padding
end AtgCheck.IslandRam
