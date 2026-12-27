import AtgCheck.PlatformScanner
import AtgCheck.PlatformAllocation

/-! Use the catalog header width, which can be much smaller than the
controller's entire label capacity. The encoding depends only on the
catalog and accelerator. It works for every installed script and source. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge
open OAI.NumberTheory.Transcendence Tensor TensorRate TensorRate.Copy
open StageDescent StageDescent.Series Filter Budget
open scoped Classical

namespace Catalog
variable {A B X : Type} {v E : ℕ} (p : Catalog B X) (a : Accelerator A X v)

def ranks := p.bits+1+a.bits+1

def atExponent (E : ℕ) (j : ℤ) (i : Option (p.Kept E) × a.Desc) : Prop :=
  i.1.elim 0 (fun z => p.shift z.val) + a.power i.2 = j

def checker (E : ℕ) (j : ℤ) : Link.Report (p.atExponent a E j) (p.ranks a) :=
  (Link.Report.compile _ (by
    have l := Fintype.card_le_of_injective _ (p.canonical E)
    have r := Fintype.card_le_of_injective _ a.code.injective
    rw [words] at l r
    rw [Fintype.card_prod,ranks,pow_succ,pow_add]
    exact (Nat.mul_le_mul l r).trans_lt (by
      have : 0 < 2^(p.bits+1)*2^a.bits := by positivity
      omega))).some

end Catalog

namespace Script
variable {F : Type} {frame : Bundle F} {s : Size} {d t v D : ℕ} {u : Board frame s d t}
  {y : Display u.Input frame.Index v D} {p : Catalog y.Port frame.Index}
  (r : Script p) (q : Word d) (j : ℤ)

def checker : Link.Report (fun i => Main.exponent (r.book.run q) y.a i = j) (p.ranks y.a) :=
  p.checker y.a s.E j

theorem same (r' : Script p) (q' : Word d) : r.checker q j = r'.checker q' j := rfl

end Script

theorem report_budget (b : Budget) {D : ℕ → ℕ} (slow : Slow J (fun n => D n)) :
    ∀ᶠ n in atTop, ∀ {A B X : Type} (p : Catalog B X) (a : Accelerator A X (V n)),
      Bounded b n p → a.bits ≤ D n → ∀ i j,
      (p.jobs i).graph.bits + Fintype.card (p.checker a (b.E n) j).scan.Bit ≤ b.limit n ∧
      412*Fintype.card (Option (p.checker a (b.E n) j).scan.Row)+12 ≤ b.B n := by
  have seed : Spare (fun n => (b.D n:ℝ)) (fun n => b.B n) :=
    b.headers.lhs (Eventually.of_forall fun _ =>
      le_mul_of_one_le_right (Nat.cast_nonneg _) (hp_unit (Nat.cast_nonneg _)))
  have aux := seed.add (Spare.slow (slow.add (Slow.const J 5)) (b.A+(b.K-10*b.c)))
  have tape := b.pins _ (b.steps.add (Spare.slow (slow.add (Slow.const J 5)) b.A))
  filter_upwards [b.traffic,b.branch,tape (1/4) (by norm_num),
    aux (1/500) (by norm_num)] with n traffic branch t c A B X p a h short i j
  have header := h.header
  rw [(p.checker a (b.E n) j).width,Fintype.card_option,(p.checker a (b.E n) j).count]
  have code : 500*(b.D n + (D n+5)) ≤ b.B n := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    change (b.D n:ℝ) + ((D n:ℝ)+5) ≤ 1/500*(b.B n:ℝ) at c
    linarith
  have msg : 2*(p.jobs i).graph.bits ≤ b.limit n := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    linarith [(h.traffic i).trans_lt traffic.1,Nat.cast_nonneg (α:=ℝ) (b.limit n)]
  have bits : 4*(b.m n+(D n+5)) ≤ b.limit n := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    linarith
  unfold Catalog.ranks
  omega

end AtgCheck.Feedback.Bridge
