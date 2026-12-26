import AtgCheck.ProbeMatching

/-! An arbitrary permutation layout with local tests. Each demand occurs at a distinct root along its own data path. Probe tests are indexed by the matching actually installed. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

variable {n N l : ℕ} {P : Params} {x y : Distances n N k}

structure Layout (M : ℝ) (n N k l : ℕ) [NeZero l] where
  board : Board (Tile n N)
  Root : Type
  [roots : Fintype Root]
  core : Root → Scope (Item n N k)
  tested : Finset (Chain (Tile n N) l) → Root → Scope (Item n N k)
  data : DataCover M core
  probes (S) : board.Proper S → ProbeCover M S (tested S)

attribute [instance] Layout.roots

namespace Layout
variable [NeZero l] (A : Layout P.M n N k l)

def probesFor (s : ℝ) (x : Distances n N k) :=
  A.board.select (P.mark s x) l

def discrepancy (A : Layout M n N k l) (x : Distances n N k) :=
  Survey.total A.core x/n

def after (s : ℝ) (x y : Distances n N k) :=
  Survey.total (A.tested (A.probesFor s x)) y/n

def net (s : ℝ) (x y : Distances n N k) :=
  P.margin s (A.probesFor s x).card y x

lemma proper (s : ℝ) (x : Distances n N k) : A.board.Proper (A.probesFor s x) :=
  A.board.selected _

variable [NeZero n] [NeZero k] [NeZero N] [Laws]

/-- Finite, uniform form of the activation inequality. The choices of
the large scale and the permissible mean errors do not depend on n. -/
theorem force (r : P.Ready k N l δ) (spare : P.Spare l A.board k)
    (hs : 0 < s) (unit : s ≤ 1) (h : P.Box x) (ex : 0 < P.excess s x)
    (core : A.discrepancy x ≤ δ/(2*N))
    (post : A.after s x y ≤ P.density k N l*δ/4) :
    P.fee*P.density k N l/2 ≤ A.net s x y := by
  have e := Params.heavy h A.data r.control r.short r.pre r.pos core hs unit ex
  have packed := A.board.packed (P.mark s x) (l:=l)
  exact Params.reward r hs.le unit packed (A.probes _ (A.proper s x))
    (Params.many spare packed e h unit) post

omit [Laws] [NeZero k] [NeZero N] in
lemma net_upper (unit : s ≤ 1) (h : P.Box x) (g : P.Box y) :
    A.net s x y ≤ (P.c+P.B N)*P.base k N := by
  have nn : 0 ≤ P.c+P.B N := add_nonneg P.strong.le (P.B_nn _)
  have b : innerN n (y-x) (y-x) ≤ P.base k N := by
    rw [← Params.top (P:=P) (k:=k) (n:=n) (N:=N),innerN,innerN]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro i _
    have e : |y i-x i| ≤ Family.top P.atom i :=
      abs_le.mpr ⟨by linarith [(h i).2,(g i).1],by linarith [(g i).2,(h i).1]⟩
    rw [Pi.sub_apply,← sq,← sq]
    exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) e 2)
  have pos : 0 ≤ P.padding n (A.probesFor s x).card :=
    div_nonneg (mul_nonneg P.fee_pos.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  exact (sub_le_self _ pos).trans ((mul_le_of_le_one_left
    (show 0 ≤ P.D y x from Family.nonnegative ..) (by linarith : s/2 ≤ 1)).trans
    ((P.upper _ _).trans (mul_le_mul_of_nonneg_left b nn)))

end Layout

end AtgCheck.Probe
