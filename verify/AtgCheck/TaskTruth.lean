import AtgCheck.TaskBranch

/-! Tabulate arbitrary ternary factors using only the existing dictionary.
The derivation includes the data rows, the left/right offsets and all
the actual instruction fields. -/
namespace AtgCheck.Tasks.Truth

def masked (n : ℕ) (h : n ≤ 3) (f : ℕ → Digit) : Program (n+1) :=
  direct (n+1) (by omega) (fun i => if i < 2^n then some false else f (i-2^n))

lemma masked_eval (n : ℕ) (h : n ≤ 3) (f : ℕ → Digit) :
    matchesRow (masked n h f) f := by
  intro e xs hx
  have lt := addr_lt xs
  rw [hx] at lt
  unfold masked direct
  dsimp only
  rw [literal_eval _ _ (by simp [hx]),addr_cons,hx]
  cases e <;> simp [lt,numeral]

def enabled : (n : ℕ) → (ℕ → Digit) → Program (n+1)
  | 0, f => masked 0 (by decide) f
  | n+1, f =>
    if h : n+1 ≤ 3 then masked _ h f
    else combineBranches (enabled n f) (enabled n (fun i => f (2^n+i)))

lemma enabled_eval (n : ℕ) (f : ℕ → Digit) : matchesRow (enabled n f) f := by
  induction n generalizing f with
  | zero => exact masked_eval _ _ f
  | succ n ih =>
    rw [enabled]
    split
    · exact masked_eval _ _ f
    · exact selected _ _ _ (ih _) (ih _)

def compile (n : ℕ) (f : ℕ → Digit) : Program n :=
  if h : n ≤ 4 then direct n h f else always (enabled n f)

theorem compiled (n : ℕ) (f : ℕ → Digit) (xs : Bits) (h : xs.length = n) :
    (compile n f).table.eval xs = numeral (f (address xs)) := by
  unfold compile
  split
  · exact literal_eval f xs h
  · rw [always_eval _ _ h, enabled_eval n f true xs h]
    rfl

def encode {n : ℕ} (p : Program n) (xs : Bits) (h : xs.length = n) : Key :=
  ⟨p.nodes, ⟨xs,h.trans p.width.symm⟩⟩

theorem query (n : ℕ) (f : ℕ → Digit) (xs : Bits) (h : xs.length = n)
    (ks : List Key) (mem : encode (compile n f) xs h ∈ ks) :
    (Trie.compile answer ks).scan (key.put (encode (compile n f) xs h)) =
      numeral (f (address xs)) := by
  rw [dictionary mem (compile n f).valid]
  exact compiled n f xs h

end AtgCheck.Tasks.Truth
