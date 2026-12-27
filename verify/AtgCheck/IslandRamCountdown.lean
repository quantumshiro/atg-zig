import AtgCheck.IslandRamDispatch

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

namespace Dispatch
variable {b one : ℕ} {s : State} {t : Tape} {k : Code} {cs : List Code}

lemma head {x skip : Code} {xs : List Code}
    (h : run b s (scan one (x::xs) skip ++ k) t ≠ 0) : ∃ u, t=0::u := by
  cases t with
  | nil => exact (h rfl).elim
  | cons j u =>
    simp only [scan,tests,List.cons_append,run] at h
    split at h
    · rename_i e
      exact ⟨u,by rw [e]⟩
    contradiction

theorem selected {skip : Code} (r : s.acc < 2^b) (v : s.mem one = 1)
    (h : run b s (scan one cs skip ++ k) t ≠ 0) :
    s.acc < cs.length ∧ ∃ u, t = zeros (duration s.acc) ++ u := by
  induction cs generalizing skip s t with
  | nil =>
    simp only [scan,tests,List.cons_append,reject,ne_eq,not_true_eq_false] at h
  | cons x xs ih =>
    obtain ⟨u,rfl⟩ := head h
    by_cases z : s.acc=0
    · rw [z]
      exact ⟨Nat.zero_lt_succ _,u,rfl⟩
    rw [nonzero _ _ _ z] at h
    split at h
    · contradiction
    cases u with
    | nil => exact (h rfl).elim
    | cons y u =>
      rw [run] at h
      by_cases j : y=0
      · subst y
        rw [if_pos rfl,show s.weight (.sub one) = 1 from rfl,one_mul,State.update,v,
          show s.acc + 2^b - 1 = (s.acc-1)+2^b by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)] at h
        have nr : (s.put (s.acc-1)).acc < 2^b := by change s.acc-1 < _;omega
        obtain ⟨a,u,eq⟩ := ih nr v h
        change s.acc - 1 < xs.length at a
        have e : duration s.acc = duration (s.put (s.acc-1)).acc+1+1 := by
          simp only [duration,State.put]; omega
        exact ⟨by rw [List.length_cons];omega,u,by rw [e,zeros_cons,zeros_cons,List.cons_append,
          List.cons_append,eq]⟩
      rw [if_neg j] at h
      contradiction

def after (xs : List Code) := exitCode xs (body xs) ++ body xs
def cost (xs : List Code) : ℕ := if xs.isEmpty then 0 else 2
def clear (xs : List Code) (s : State) := if xs.isEmpty then s else s.put 0

lemma exit (xs : List Code) :
    run b s (after xs ++ k) (zeros (cost xs) ++ t) = run b (clear xs s) k t := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    let tail := body (x::xs)
    change run b s (.act (.lit 0):: .branch tail.length :: (tail++k)) (0::0::t) =
      run b (s.put 0) k t
    rw [run,if_pos rfl,show s.weight (.lit 0)=1 from rfl,one_mul,run,if_pos rfl,jump,
      if_pos (show (s.update b (.lit 0)).acc = 0 from rfl),List.drop_left]
    rfl

lemma leaves {xs : List Code} (h : run b s (after xs ++ k) t ≠ 0) :
    ∃ u, t = zeros (cost xs) ++ u := by
  cases xs with
  | nil => exact ⟨t,rfl⟩
  | cons x xs =>
    let tail := body (x::xs)
    change run b s (.act (.lit 0):: .branch tail.length :: (tail++k)) t ≠ 0 at h
    cases t with
    | nil => exact (h rfl).elim
    | cons i u =>
      rw [run] at h
      split at h
      · rename_i hi
        subst i
        cases u with
        | nil => simp [run] at h
        | cons j u =>
          rw [run] at h
          split at h
          · rename_i hj
            subst j
            exact ⟨u,rfl⟩
          simp at h
      contradiction

lemma drop {i : ℕ} (h : i < cs.length) :
    body (cs.drop i) = cs[i] ++ after (cs.drop (i+1)) := by
  rw [List.drop_eq_getElem_cons h,body,arm,after,List.append_assoc]

end Dispatch
end AtgCheck.IslandRam
