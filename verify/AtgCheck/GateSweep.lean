import AtgCheck.GateStep

/-! A uniform grid of cuts in place of bisection. Each branch uses the
first upward step. Its predecessor, if present, is a downward step.
All unused steps are executed at the current location. -/
noncomputable section
namespace AtgCheck.Motion
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open scoped Classical Pointwise RealInnerProductSpace

namespace Gate
variable {P : Type} {g : Gate P} {k : g.Alt} {t r δ : ℝ}

def Fee (g : Gate P) (k : g.Alt) (t : ℝ) (e : Bool) (r : ℝ) : Prop :=
  ∀ {E K : Type} [PseudoMetricSpace E] [Field K] {π : Price K E} {a b z : E},
    Segment π a b z t → g.Route k π a b (if e then b else a) z r

def Balanced (g : Gate P) (k : g.Alt) (t δ : ℝ) : Prop :=
  ∃ A B : ℝ, (1-t)*A + t*B ≤ δ ∧ g.Fee k t false A ∧ g.Fee k t true B

lemma symbol_bits (h : ℕ) : bits (Fin (2^h)) = (h : ℝ) := by
  simp [bits,Real.logb_pow,Real.logb_self_eq_one]

lemma pass [Fintype P] (f : Gate P) (j : f.Alt)
    (h : Balanced g k t δ) : (f.chain g).Balanced (j,k) t δ := by
  obtain ⟨A,B,le,left,right⟩ := h
  refine ⟨A,B,le,?_,?_⟩
  · intro E K _ _ π a b z s
    exact ((stay f j (s.start (d_self π a).le)).then_do (left s)).relax (by simp)
  intro E K _ _ π a b z s
  exact ((stay f j (s.finish (d_self π b).le)).then_do (right s)).relax (by simp)

lemma next_cut {p d : ℕ} {c : ℝ} {f : Gate (Fin p)} {l : f.Alt}
    (deg : Degree p c d) (lo : 0 ≤ t) (hδ : 0 ≤ δ)
    (h : f.Fee l t true ((1-t)*(c+δ)+1)) :
    ((split deg.lt.le).chain f).Balanced (false,l) t (δ+2) := by
  let B := (1-t)*(c+δ)+1
  refine ⟨(-c+1)+B,B,?_,?_,?_⟩
  · unfold B
    linarith [mul_nonneg hδ lo]
  · intro E K _ _ π a b z s
    have start := from_a deg (s.finish (d_self π b).le)
    exact (start.then_do (h s)).relax (by simp [B])
  intro E K _ _ π a b z s
  have start := stay (split deg.lt.le) false (s.finish (d_self π b).le)
  exact (start.then_do (h s)).relax (by simp [B])

theorem sweep {h : ℕ} (hh : 0 < h) (hδ : 0 ≤ δ) (n : ℕ)
    (low : - (h:ℝ) ≤ h - n * δ) :
    ∃ f : Gate (Fin (2^h)), bits f.Alt = (n:ℝ)+1 ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ k : f.Alt,
        f.Fee k t true ((1-t)*(h-n*δ)+1) ∨ f.Balanced k t (δ+2) := by
  induction n with
  | zero =>
    have deg := choose_degree (c := h) hh (by simp)
    refine ⟨split deg.lt.le,by change bits Bool = _; simp,?_⟩
    intro t lo hi k
    change Bool at k
    cases k with
    | true =>
      left
      intro E K _ _ π a b z s
      simpa using from_b deg s
    | false =>
      right
      refine ⟨-t*h+1, -t*h+1+h,by linarith,?_,?_⟩
      · intro E K _ _ π a b z s
        exact from_a deg s
      intro E K _ _ π a b z s
      have le : π.d b a ≤ dist a b := by rw [π.d_symm]; exact s.whole
      simpa only [symbol_bits,ite_true] using (from_a deg s).relay le
  | succ n ih =>
    rw [Nat.cast_succ] at low ⊢
    let c := (h:ℝ) - (n+1)*δ
    have deg := choose_degree (c := c) hh (abs_le.mpr ⟨low,sub_le_self _ (by positivity)⟩)
    obtain ⟨f,hf,route⟩ := ih (by linarith)
    refine ⟨(split deg.lt.le).chain f,?_,?_⟩
    · change bits (Bool × f.Alt) = _
      rw [bits_prod,bits_bool,hf]
      ring
    intro t lo hi k
    obtain ⟨j,l⟩ := (show Bool × f.Alt from k)
    cases j with
    | true =>
      left
      intro E K _ _ π a b z s
      exact ((from_b deg s).then_do (stay f l s)).relax (by simp [c])
    | false =>
      right
      rcases route t lo hi l with B | bal
      · exact next_cut deg lo hδ (by rw [show c+δ=h-n*δ by unfold c; ring]; exact B)
      exact pass _ _ bal


/-- With m² input bits, at most m+1 bits select the branch and
the adjusted expected fee is at most 2m+2 bits per unit distance. -/
theorem grid (m : ℕ) (hm : 0 < m) :
    ∃ f : Gate (Fin (2^(m*m))), bits f.Alt = (m:ℝ)+1 ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ k : f.Alt, f.Balanced k t (2*m+2) := by
  have eq : (↑(m*m : ℕ) : ℝ) - m * (2*m) = -↑(m*m : ℕ) := by push_cast; ring
  obtain ⟨f,hf,h⟩ := sweep (Nat.mul_pos hm hm) (by positivity) m eq.ge
  refine ⟨f,hf,fun t ht ht' k => ?_⟩
  rcases h t ht ht' k with hb | both
  · rw [eq] at hb
    let B := (1-t)*(-↑(m*m : ℕ))+1
    refine ⟨B+↑(m*m : ℕ),B,?_,?_,hb⟩
    · unfold B
      linarith [(Nat.cast_nonneg (α := ℝ) m)]
    intro E K _ _ π a b z s
    exact ((hb s).relay s.whole).relax (by simp [symbol_bits,B])
  exact both

end Gate
end AtgCheck.Motion
