import AtgCheck.ZigMatrixWritten

/-! Bounds validation for the two index slices of submatrix.
Both scans precede any multiplication or allocation. Duplicates
are permitted and a zero-length slice vacuously passes. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Mtx
variable {d e out : Mat} {g : Heap K} {allow : Stop → Prop} {P : Heap K → Mat → Prop}
variable {rep : K → R → Prop} {X Y : ℕ → ℕ → R}
variable {xs ys : List ℕ}

def picked (xs : List ℕ) (i : ℕ) : ℕ := xs[i]?.getD 0

theorem picked_eq (hi : i < xs.length) : picked xs i = xs[i] := by
  simp [picked,hi]

def Bounded (xs : List ℕ) (limit : ℕ) := ∀ j, j < xs.length → picked xs j < limit

theorem picked_read (hv : h.Words v xs) (hi : i < xs.length) :
    h.loadWord v i = .ok (picked xs i) := by
  rw [picked_eq hi]
  exact hv.loadWord hi

namespace Bounds
variable {name : String} {limit : ℕ}

abbrev Test (name : String) := (name,Kind.word)::Sub

def guard (bound : Term (Test name) .word) : Code .mat (Test name) :=
  .guard false (.binary (.cmp .ge) d₀ bound) (.err .invalidIndex) .done

def body (p fuel : ℕ) (f : Links K) (bound : Term (Test name) .word) (i : ℕ) :
    Action (State K Sub) Mat :=
  Control.push i ((guard bound).exec p fuel f)

theorem body_eq (p fuel : ℕ) (f : Links K) (s : Stack K Sub) (h : Heap K)
    {bound : Term (Test name) .word} (i : ℕ) (he : bound.eval p h f (i,s) = .ok limit) :
    body p fuel f bound i (s,h) =
      if i < limit then Run.pure (s,h) else ((s,h),.halt (.err .invalidIndex)) := by
  unfold body Control.push guard
  rw [Code.exec,Term.binary_ok _ (show (d₀ : Term (Test name) .word).eval p h f (i,s) =
    .ok i from rfl) he,Binary.eval,Cmp.eval]
  by_cases hi : i < limit
  · rw [decide_eq_false hi.not_ge,if_pos hi]
    rfl
  rw [decide_eq_true (le_of_not_gt hi),if_neg hi]
  rfl

def Range (xs : List ℕ) (lo limit : ℕ) :=
  ∀ j, lo ≤ j → j < xs.length → picked xs j < limit

def Validated (s : Stack K Sub) (h : Heap K) (good : Prop) (x : Run (State K Sub) Mat) :=
  (good ∧ x = Run.pure (s,h)) ∨ (¬ good ∧ x = ((s,h),.halt (.err .invalidIndex)))

theorem scan (p fuel : ℕ) (f : Links K) (s : Stack K Sub) {bound : Term (Test name) .word}
    (he : ∀ i, bound.eval p h f (i,s) = .ok limit) (hv : h.Words v xs)
    (hi : i+n = xs.length) :
    Validated s h (Range xs i limit)
      ((Track.indices v).steps (body p fuel f bound) n i (s,h)) := by
  induction n generalizing i with
  | zero =>
    exact Or.inl ⟨by intro j lo up; omega,rfl⟩
  | succ n ih =>
    have hj : i < xs.length := by omega
    have get : (Track.indices (K := K) v).fetch i h = .ok (picked xs i) := picked_read hv hj
    rw [Track.steps,get,Run.expect_ok,body_eq p fuel f s h _ (he _)]
    by_cases ok : picked xs i < limit
    · rw [if_pos ok,Run.step_next]
      have e : Range xs i limit ↔ Range xs (i+1) limit := by
        constructor
        · exact fun a j lo hi => a j (by omega) hi
        intro a j lo hi
        by_cases hs : i = j
        · exact hs ▸ ok
        exact a j (by omega) hi
      rw [e]
      exact ih (by omega)
    rw [if_neg ok,Run.step_halt]
    exact Or.inr ⟨fun a => ok (a i le_rfl hj),rfl⟩

theorem result (p fuel : ℕ) (f : Links K) (s : Stack K Sub) {bound : Term (Test name) .word}
    (he : ∀ i, bound.eval p h f (i,s) = .ok limit) (hv : h.Words v xs)
    {source : Term Sub .indices} (hsrc : source.eval p h f s = .ok v) :
    Validated s h (Bounded xs limit) (Track.loop
      ((Source.indices source).eval p h f s) (fun x => Control.push x ((guard bound).exec p fuel f))
      (s,h)) := by
  have src : (Source.indices source).eval p h f s = .ok (Track.indices v) := by
    rw [Source.eval,hsrc]
    rfl
  have len : (Track.indices (K := K) v).count = some xs.length := congrArg some hv.len
  rw [src,Track.loop_eq len]
  have goal := scan p fuel f s he hv (Nat.zero_add xs.length)
  simpa [Range,Bounded] using! goal

end Bounds
end Mtx
end AtgCheck.Zig.Dense
