import AtgCheck.IslandRamEngine

noncomputable section
namespace AtgCheck.IslandRam
open Finset
open scoped Classical

/-! Dispatch by a guessed setting and a decrementing counter. All
targets are forward jumps. After the selected body we skip every
other alternative. The last body needs no exit instructions. -/
namespace Dispatch

def exitCode (more : List Code) (rest : Code) : Code :=
  if more.isEmpty then [] else [.act (.lit 0),.branch rest.length]

def arm (x : Code) (xs : List Code) (rest : Code) := x ++ exitCode xs rest

def body : List Code → Code
  | [] => []
  | x::xs => arm x xs (body xs) ++ body xs

def tests (one skip : ℕ) : List Code → Code
  | [] => [.reject]
  | x::xs =>
    let tail := if xs.isEmpty then [.reject] else
        .act (.sub one) :: tests one (skip + (arm x xs (body xs)).length) xs
    .branch (tail.length+skip) :: tail

def scan (one : ℕ) (cs : List Code) (skip : Code) :=
  tests one skip.length cs ++ skip ++ body cs

def block (one : ℕ) (cs : List Code) : Code := .guess :: scan one cs []

def duration (n : ℕ) := 1 + 2*n

variable {b one : ℕ} {s : State} {t : Tape} {k : Code} {cs : List Code}

lemma pass (d trail : Code) :
    (d++trail++k).drop (d.length+trail.length) = k := by
  rw [←List.length_append,List.drop_left]

lemma first (skip x : Code) (xs : List Code) (z : s.acc=0) :
    run b s (scan one (x::xs) skip ++ k) (0::t) = run b s (body (x::xs) ++ k) t := by
  rw [scan,tests]
  simp only [List.cons_append,run,if_true,jump,if_pos z]
  rw [List.append_assoc _ (body (x::xs)),pass]

lemma nonzero (skip x : Code) (xs : List Code) (z : s.acc ≠ 0) :
    run b s (scan one (x::xs) skip ++ k) (0::t) =
      if xs.isEmpty then 0 else
      run b s (.act (.sub one)::(scan one xs (skip++arm x xs (body xs)) ++ k)) t := by
  rw [scan,tests]
  simp only [List.cons_append,run,if_true,jump,if_neg z]
  split
  · exact reject _
  simp only [List.cons_append,scan,List.length_append,body,List.append_assoc]

lemma nonzero_step (skip x : Code) (xs : List Code) (z : s.acc ≠ 0)
    (r : s.acc < 2^b) (v : s.mem one = 1) (more : xs ≠ []) :
    run b s (scan one (x::xs) skip ++ k) (0::0::t) =
      run b (s.put (s.acc-1)) (scan one xs (skip++arm x xs (body xs)) ++ k) t := by
  rw [nonzero _ _ _ z,if_neg (by simpa using more),run,if_pos rfl,
    show s.weight (.sub one) = 1 from rfl,one_mul,State.update,v,
    show s.acc + 2^b - 1 = (s.acc-1)+2^b by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem route (skip : Code) (r : s.acc < 2^b) (v : s.mem one = 1)
    (lt : s.acc < cs.length) :
    run b s (scan one cs skip ++ k) (zeros (duration s.acc) ++ t) =
      run b (s.put 0) (body (cs.drop s.acc) ++ k) t := by
  induction cs generalizing skip s with
  | nil => simp at lt
  | cons x xs ih =>
    by_cases h : s.acc=0
    · have put : s.put 0 = s := by cases s;simp_all [State.put]
      rw [h,put,List.drop_zero]
      exact first _ _ _ h
    have e : duration s.acc = duration (s.acc-1)+1+1 := by unfold duration;omega
    have l : s.acc-1 < xs.length := by simp only [List.length_cons] at lt;omega
    have more : xs ≠ [] := by rintro rfl;simp at l
    rw [e,zeros_cons,zeros_cons,List.cons_append,List.cons_append,
      nonzero_step _ _ _ h r v more]
    have nr : (s.put (s.acc-1)).acc < 2^b := by change s.acc-1 < _;omega
    refine (ih _ nr v l).trans ?_
    have d : (x::xs).drop s.acc = xs.drop (s.acc-1) := by
      obtain ⟨a,e⟩ := Nat.exists_eq_succ_of_ne_zero h
      rw [e,List.drop_succ_cons,Nat.succ_sub_one]
    rw [d]
    rfl
end Dispatch
end AtgCheck.IslandRam
