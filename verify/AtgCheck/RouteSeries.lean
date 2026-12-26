import AtgCheck.RouteBatch

/-! Chronological output arrays compose in reverse order in the
matrix product. This lemma includes empty phases and arbitrary
spacings satisfying (17.2). -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open Radix Event AtgCheck.Circuit
variable {K A V : Type}
namespace Bank
variable {B : Bank J K} {P : Drawing} {Q : Execution B A V X}
variable {L : Layout Plane X} {es : B.Program A V X} {e : B.Tick A V X}
variable {m : ℕ} {f : Fin m → B.Tick A V X} {u : Fin m → ℝ} {time : ℕ → Time}

def roll (f : Fin m → B.Tick A V X) (es : B.Program A V X) :=
  (List.ofFn f).reverse ++ es

lemma roll_zero {f : Fin 0 → B.Tick A V X} : roll f es = es := by simp [roll]

lemma roll_succ {f : Fin (m+1) → B.Tick A V X} :
    roll f es = f (Fin.last _) :: roll (fun i => f i.castSucc) es := by
  rw [roll,roll,List.ofFn_succ_last (f:=f),List.reverse_append]
  rfl

lemma roll_length : (roll f es).length = m + es.length := by simp [roll]

lemma roll_spec {g : Fin m → Gate (B.Store A) V X} (h : ∀ i, (f i).spec = some (g i)) :
    (roll f es).filterMap Event.spec =
      (List.ofFn g).reverse ++ es.filterMap Event.spec := by
  induction m with
  | zero => simp [roll]
  | succ m ih =>
    rw [roll_succ,List.filterMap_cons,h,
      ih (f:=fun i : Fin m => f i.castSucc) (g:=fun i => g i.castSucc) (fun i => h _),
      List.ofFn_succ_last (f:=g),List.reverse_append]
    rfl

lemma roll_end (start : elapsed es ≤ x) (last : ∀ i, off (f i) ≤ x) :
    elapsed (roll f es) ≤ x := by
  cases m with
  | zero => rw [roll_zero];exact start
  | succ => rw [roll_succ];exact last _

variable [Fintype J] [Fintype K] [Fintype A]

structure Series (Q : Execution B A V X) (P : Drawing) (L : Layout Plane X)
    (s : ℝ) (time : ℕ → Time) (u : Fin m → ℝ) (f : Fin m → B.Tick A V X) : Prop where
  start : ∀ i, (Q.op (f i)).start = time i.val
  finish : ∀ i, (Q.op (f i)).finish = time (i.val+1)
  off : ∀ i, Event.off (f i) = u i
  low : ∀ i, (f i).low = beginCut s (sample s (u i))
  ready : ∀ i, Ready Q P L s (f i)

theorem Series.install (hs : 3 ≤ s) (dates : Spaced s a u)
    (h : Series Q P L s time u f) (base : Calendar Q P L s es)
    (link : time 0 = Q.previous es) (early : elapsed es ≤ endCut s a) :
    Calendar Q P L s (roll f es) ∧ Q.previous (roll f es) = time m := by
  induction m with
  | zero => rw [roll_zero];exact ⟨base,link.symm⟩
  | succ m ih =>
    let g (i : Fin m) := f i.castSucc
    let v (i : Fin m) := u i.castSucc
    let i := Fin.last m
    have partialDates : Spaced s a v := ⟨fun j => dates.start _,fun j => dates.finish _,
      fun j k l => dates.gaps _ _ (Fin.castSucc_lt_castSucc_iff.mpr l)⟩
    have sub : Series Q P L s time v g := ⟨fun _ => h.start _,fun _ => h.finish _,
      fun _ => h.off _,fun _ => h.low _,fun _ => h.ready _⟩
    obtain ⟨prev,ts⟩ := ih partialDates sub
    rw [roll_succ]
    refine ⟨prev.push (h.ready i) ((h.start i).trans ts.symm) ?_,h.finish i⟩
    rw [h.low]
    apply roll_end (early.trans (dates.first_clear hs i))
    intro j
    rw [h.off]
    exact dates.separate hs (Fin.castSucc_lt_last j)

end Bank
end AtgCheck.Route
