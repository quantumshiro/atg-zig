import AtgCheck.IslandRamCountdown

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

namespace Dispatch
variable {b one n base : ℕ} {m : Mem} {s : State} {t : Tape} {k : Code}
  {c : Fin n → Code} {P : Fin n → Type} {f : (i : Fin n) → P i → Tape}
  {a : (i : Fin n) → P i → ℤ}

def header (i : Fin n) : Tape := i.val::zeros (duration i.val)
def suffix (c : Fin n → Code) (i : Fin n) := (List.ofFn c).drop (i.val+1)
def encode (c : Fin n → Code) (f : (i : Fin n) → P i → Tape)
    (p : Sigma P) : Tape := header p.1 ++ f p.1 p.2 ++ zeros (cost (suffix c p.1))

lemma seek (h : n ≤ 2^b) (v : s.mem one = 1) (i : Fin n) :
    run b s (block one (List.ofFn c) ++ k) (header i ++ t) =
      run b (s.put 0) (c i ++ (after (suffix c i) ++ k)) t := by
  have d := i.isLt.trans_le h
  rw [block,List.cons_append,header,List.cons_append,run,if_pos d]
  let y := s.put i.val
  have l : y.acc < (List.ofFn c).length := by rw [List.length_ofFn]; exact i.isLt
  refine (route (s:=y) _ d v l).trans ?_
  rw [drop l,List.getElem_ofFn,List.append_assoc]
  rfl

lemma exists_setting (v : s.mem one = 1) (ok : run b s (block one (List.ofFn c) ++ k) t ≠ 0) :
    ∃ (i : Fin n) (u : Tape), t = header i ++ u := by
  cases t with
  | nil => exact (ok rfl).elim
  | cons x xs =>
    rw [block,List.cons_append,run] at ok
    split at ok
    · rename_i lt
      obtain ⟨a,u,rfl⟩ := selected (s:=s.put x) lt v ok
      rw [List.length_ofFn] at a
      exact ⟨⟨x,a⟩,u,rfl⟩
    contradiction

lemma encode_unique (ready : ∀ i, Exact b (c i) (f i) (a i) (Below base m) (fun _ => Below base m))
    {p q : Sigma P} {y z : Tape} (e : encode c f p ++ y = encode c f q ++ z) :
    p=q ∧ y=z := by
  rcases p with ⟨i,p⟩
  rcases q with ⟨j,q⟩
  simp only [encode,header,List.append_assoc,List.cons_append,List.cons.injEq] at e
  obtain ⟨idx,tail⟩ := e
  obtain rfl := Fin.ext idx
  obtain ⟨rfl,u⟩ := (ready i).unique (List.append_cancel_left tail)
  exact ⟨rfl,List.append_cancel_left u⟩

theorem exact (h : n ≤ 2^b) (small : one < base) (v : m one = 1)
    (ready : ∀ i, Exact b (c i) (f i) (a i) (Below base m) (fun _ => Below base m)) :
    Exact b (block one (List.ofFn c)) (encode c f) (fun p => a p.1 p.2)
      (Below base m) (fun _ => Below base m) := by
  constructor
  · rintro ⟨i,w⟩ x mem
    simp only [encode,header,List.mem_append,List.mem_cons] at mem
    rcases mem with ((rfl|mem)|mem)|mem
    · exact i.isLt.trans_le h
    · exact Exact.zeros_fit b _ _ mem
    · exact (ready i).fits w _ mem
    · exact Exact.zeros_fit b _ _ mem
  · exact fun u => encode_unique ready u
  · rintro s hs ⟨i,w⟩
    obtain ⟨y,r,ev⟩ := (ready i).enter (hs.put 0) w
    have hc : Below base m (clear (suffix c i) y) := by
      unfold clear
      split
      · exact r
      exact r.put _
    refine ⟨_,hc,fun k t => ?_⟩
    simp only [encode,List.append_assoc]
    rw [seek h ((hs _ small).trans v),ev,exit]
  · intro s hs k t ok
    have read := (hs _ small).trans v
    obtain ⟨i,u,rfl⟩ := exists_setting read ok
    rw [seek h read] at ok
    obtain ⟨w,y,rfl⟩ := (ready i).complete (hs.put 0) ok
    obtain ⟨z,_,ev⟩ := (ready i).enter (hs.put 0) w
    rw [ev] at ok
    obtain ⟨t,rfl⟩ := leaves (right_ne_zero_of_mul ok)
    exact ⟨⟨i,w⟩,t,by simp only [encode,List.append_assoc]⟩
end Dispatch
end AtgCheck.IslandRam
