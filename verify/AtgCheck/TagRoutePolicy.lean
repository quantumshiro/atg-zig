import AtgCheck.TagRouteSettings

/-! The core test and the current installed test are the only local reductions requested by the controller. Each round may consume its own histogram via its slot number. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Settings
open Tests
variable [NeZero l] {P : Params} {D : Settings} {A : Layout P.M n N k l}

variable {p : Ledger (Item n N k)}

def scoreTest (g : ℕ) (S : J → Scope I) [Fintype J] (x : I → ℝ) :=
  ∑ j, ⌈g*(S j).test x⌉₊

lemma certify [Fintype J] {S : J → Scope I} {x : I → ℝ} {g : ℕ}
    (hg : 0 < g) (h : scoreTest g S x ≤ g*a) :
    Survey.total S x ≤ a := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hg)
  rw [Survey.total,mul_sum]
  rw [scoreTest,Nat.cast_sum] at h
  exact (sum_le_sum fun j _ => Nat.le_ceil _).trans h

def accept (D : Settings) (P : Params) (S : J → Scope (Item n N k))
    [Fintype J] (a s : ℝ) (p : Ledger (Item n N k)) :=
  scoreTest D.g S (p.rounded P.atom D.g D.w s) ≤ D.g*(a*n)

def core (D : Settings) (A : Layout P.M n N k l) (s : ℝ) :=
  D.accept P A.core (D.δ/(2*N)) s

def grid (D : Settings) (P : Params) (s : ℝ) (p : Ledger (Item n N k)) :=
  p.rounded P.atom D.g D.w s

def review (D : Settings) (A : Layout P.M n N k l) (s : ℝ)
    (p : Ledger (Item n N k)) (j : ℕ) :=
  D.accept P (installed A s (D.grid P s p)) (post P k N l D.δ)
    ((Restore.route p s D.m).time D.m j)

def cheap (D : Settings) (P : Params) (s : ℝ) (p : Ledger (Item n N k)) :=
  P.excess s (D.grid P s p) ≤ 1/4

abbrev State (n N k : ℕ) := Ledger (Item n N k)
abbrev LocalRun (n N k : ℕ) := ℕ → State n N k → State n N k

structure Policy (D : Settings) (A : Layout P.M n N k l) where
  reduce : ℕ → ℝ → LocalRun n N k
  check : ℕ → ℝ → State n N k → ℕ → LocalRun n N k
  plain (b : ℕ) (s : ℝ) : D.stop ≤ s → s ≤ 1 →
    Ledger.Reduces P.atom n D.w D.H s D.γ (D.core A s) (reduce b s)
  probe (b : ℕ) (s : ℝ) (p : State n N k) : D.stop ≤ s → s ≤ 1 →
    p.capped D.w D.H → D.core A s p → ¬ D.cheap P s p →
    ∀ j < D.m, Ledger.Reduces P.atom n D.w D.H
      ((Restore.route p s D.m).time D.m j) D.γ (D.review A s p j) (check b s p j)

def probe (T : Policy D A) (b : ℕ) (s : ℝ) (p : State n N k) :=
  Restore.result P.atom n D.m D.w D.H D.L s (price A s (D.grid P s p))
    (D.review A s p) (T.check b s p) p

def act (T : Policy D A) (b : ℕ) (s : ℝ) (i : ℕ) (p : State n N k) :=
  if D.core A s p then probe T (b*D.L+i) s p else T.reduce b s i p

variable [NeZero n] [NeZero N] [NeZero k]

theorem Good.probe_drop (h : D.Good A) (T : Policy D A) (b : ℕ)
    (hs : D.stop ≤ s) (unit : s ≤ 1) (c : p.capped D.w D.H)
    (small : D.core A s p) (high : ¬ D.cheap P s p) :
    (probe T b s p).capped D.w D.H ∧
    (probe T b s p).score P.atom n D.w s ≤ p.score P.atom n D.w s - D.γ := by
  have f := T.probe b s p hs unit c small high
  have d := Restore.decrease c (half_pos D.pos) (div_le_div_of_nonneg_right hs (by norm_num)) unit
    (price_le A h.ready s (D.grid P s p)) (show slack P k N l ≤ 1 from min_le_left ..)
    h.reg h.decrease.le h.fuel h.mesh f
  have a := D.pos.trans_le hs
  have y := d (fun j hj r _ pass => by
    have ps := (Restore.fits c (half_pos D.pos) (div_le_div_of_nonneg_right hs (by norm_num)) unit h.mesh.steps).range j hj.le
    exact separation A h.ready h.spare h.roots h.reg a unit
      (Box.feasible P.atom a (p.nn _))
      (Box.feasible P.atom ((half_pos D.pos).trans_le ps.1) (r.nn _))
      h.grid h.precision h.tolerance (lt_of_not_ge high) (certify h.grid small) (certify h.grid pass))
  exact ⟨y.1,y.2.trans (sub_le_sub_left h.margin _)⟩

theorem Good.reduces (h : D.Good A) (T : Policy D A) (b : ℕ)
    (hs : D.stop ≤ s) (unit : s ≤ 1) :
    Ledger.Reduces P.atom n D.w D.H s D.γ (D.cheap P s) (act T b s) := by
  constructor
  intro i p c high
  rw [act]
  by_cases e : D.core A s p
  · rw [if_pos e]
    exact h.probe_drop T _ hs unit c e high
  rw [if_neg e]
  exact (T.plain b s hs unit).drop i p c e

end Settings

end AtgCheck.TagRoute
