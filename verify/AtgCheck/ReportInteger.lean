import AtgCheck.ReportSelect

/-! Natural-number reports and denominator-free comparisons used by
the finite selector. The centered score uses truncated subtraction.
The untruncated difference is nonnegative on every genuine report. -/
namespace AtgCheck.Repack.Grid
open Finset Walsh
open scoped BigOperators
variable {H I J V : Type} [Field H] [Fintype H] [Fintype I]

structure Report (r : ℕ) where
  sum : ℕ
  squares : ℕ
  stripes : Fin r → ℕ
  raw : ℕ

namespace Report
variable {r : ℕ} (b : Report r)

noncomputable def real : Row r := ⟨b.sum,b.squares,fun i => b.stripes i,b.raw⟩

def badSlice (n cap : ℕ) : Bool :=
  decide (∃ i, n*b.sum+cap < n*r*b.stripes i)

def dev (L t : ℕ) := L * (L*b.raw - t*b.sum^2)

theorem bad_iff (n cap : ℕ) : b.badSlice n cap = true ↔ marked n cap b.real := by
  rw [badSlice, decide_eq_true_eq, marked]
  refine exists_congr fun i => ?_
  simp only [real]
  norm_cast

variable (c : Grid H V) (f : V → Rows H I) (M : J → H →+ Bits I)
  (p : Pick H J) (v : V)

open scoped Classical in
theorem exact_dev {b : Report c.R} (ok : b.real = c.record f M p v) :
    (b.dev (Fintype.card H * Fintype.card (Bits I)) (c.t v):ℝ) =
      lanes H I ^ 2 * ∑ g ∈ c.groups v, ∑ i,
        (work (f v) M g p i - g.card*μ (f v))^2 := by
  have hsum : (b.sum:ℝ) = rowSum (f v) := congrArg Row.sum ok
  have hraw : (b.raw:ℝ) = c.raw f M p v := congrArg Row.raw ok
  have good : (c.t v:ℝ) * rowSum (f v)^2 ≤ lanes H I * c.raw f M p v := by
    have nn : 0 ≤ lanes H I * (lanes H I * c.raw f M p v - (c.t v:ℝ) * rowSum (f v)^2) := by
      rw [recover]
      exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right nn (by unfold lanes; positivity))
  have z : c.t v * b.sum^2 ≤ Fintype.card H * Fintype.card (Bits I) * b.raw := by
    rw [← hsum,← hraw,lanes] at good
    exact_mod_cast good
  rw [← recover, dev, Nat.cast_mul, Nat.cast_sub z]
  push_cast
  rw [hraw,hsum,lanes]

end Report

structure Score where
  bad : ℕ
  energy : ℕ
  deriving DecidableEq, Repr

namespace Score

def pass (q : Score) (high limit bound : ℕ) : Bool :=
  decide (q.bad*high ≤ limit ∧ q.energy ≤ bound)

def first (high limit bound : ℕ) : List Score → Option (ℕ × Score)
  | [] => none
  | x::xs => if pass x high limit bound then some (1,x)
      else (first high limit bound xs).map fun y => (y.1+1,y.2)

variable {high limit bound : ℕ}

/-- The search uses one-based ordinals. Every preceding candidate
fails at least one test. The suffix may contain further passes. -/
theorem first_iff (l : List Score) (k : ℕ) (y : Score) :
    first high limit bound l = some (k,y) ↔
    ∃ a b, l = a ++ y :: b ∧ k = a.length + 1 ∧ y.pass high limit bound ∧
      ∀ x ∈ a, x.pass high limit bound = false := by
  induction l generalizing k with
  | nil =>
    simp only [first,reduceCtorEq,false_iff,not_exists]
    intro a b
    cases a <;> simp
  | cons z zs ih =>
    constructor
    · rw [first]
      split
      · intro e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
        exact ⟨[],zs,rfl,rfl,by assumption,by simp⟩
      · intro e
        obtain ⟨⟨j,w⟩,eqn,h⟩ := Option.map_eq_some_iff.mp e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        obtain ⟨a,b,hj,eq,ok,hz⟩ := (ih j).mp eqn
        exact ⟨z::a,b,by simp [hj],by simp [eq],ok,by simpa using And.intro (by simp_all : z.pass high limit bound = false) hz⟩
    · rintro ⟨a,b,e,rfl,ok,h⟩
      cases a with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at e
        obtain ⟨rfl,rfl⟩ := e
        simp [first,ok]
      | cons u us =>
        simp only [List.cons_append,List.cons.injEq] at e
        obtain ⟨rfl,rfl⟩ := e
        have ez := h z (List.mem_cons_self)
        have q := (ih (us.length+1)).mpr ⟨us,b,rfl,rfl,ok,fun x hx => h x (List.mem_cons_of_mem z hx)⟩
        simp [first,ez,q]


def summarize {n r : ℕ} (rows : Fin n → Report r) (t : Fin n → ℕ) (L cap : ℕ) :
    Score := ⟨∑ v, ((rows v).badSlice n cap).toNat, ∑ v, (rows v).dev L (t v)⟩

open scoped Classical in
theorem summary_correct {n : ℕ} (c : Grid H (Fin n)) (f : Fin n → Rows H I)
    (M : J → H →+ Bits I) (p : Pick H J) (cap : ℕ)
    (rows : Fin n → Report c.R) (ok : ∀ v, (rows v).real = c.record f M p v) :
    let q := summarize rows c.t (Fintype.card H * Fintype.card (Bits I)) cap
    q.bad = (univ.filter (fun v => marked n cap (c.record f M p v))).card ∧
    (q.energy:ℝ) = lanes H I ^ 2 * deviations f c.groups M p := by
  constructor
  · simp only [summarize, card_filter]
    refine sum_congr rfl (fun v _ => ?_)
    rw [← ok v, ← Report.bad_iff]
    cases (rows v).badSlice n cap <;> simp
  · simp only [summarize, Nat.cast_sum, deviations]
    rw [mul_sum]
    exact sum_congr rfl (fun v _ => Report.exact_dev c f M p v (ok v))


end Score
end AtgCheck.Repack.Grid
