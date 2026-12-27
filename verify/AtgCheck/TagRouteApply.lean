import AtgCheck.TagRoutePile

/-! Availability and the linearized ledger for a simultaneous round. Consume before refunding. Clipping is deferred until the whole round has been posted. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Pile
open Motif
variable {A : J → Scope I} [Fintype J] [Fintype I]
    {F : J → Finset X} {v : I → X} {x : I → ℝ} {s h : ℕ} {C : ℝ}

variable {U : Pile A} {w : ℕ} {q : I → Atom} {p : Ledger I} {H σ : ℝ}

def gross (U : Pile A) (C : ℝ) (n w : ℕ) (p : Ledger I) : Ledger I :=
  ⟨p.paid+U.cash C/((n:ℝ)*w),p.pending-U.take+U.back⟩

def covered (U : Pile A) (p : Ledger I) := U.take ≤ p.pending

def impulse (U : Pile A) (w : ℕ) := Ledger.scaled w U.back-Ledger.scaled w U.take

variable (ok : U.Paid (p.proposal q w t) h s k C)
include ok

lemma Paid.available (hw : 0 < w) (hh : 0 < h) (hσ : 0 < σ) (ts : σ ≤ t)
    (reg : Box.Regular q n H) (u : (k:ℝ) ≤ α*w)
    (a : s*α ≤ σ*(2*(1/H))*(1/h)) : U.covered p := by
  intro i
  by_cases e : U.take i = 0
  · rw [e]; exact Nat.zero_le _
  have hn := ok.needed e
  have hp := reg.positive
  have m := Box.demand q (z:=p.load w) (hσ.trans_le ts) i
  have d := (mul_le_mul
    (mul_le_mul ts (mul_le_mul_of_nonneg_left (reg.strong i) (by norm_num))
      (by positivity) (hσ.trans_le ts).le)
    hn (by positivity) (mul_nonneg (hσ.trans_le ts).le
      (mul_nonneg (by norm_num) (q i).positive.le))).trans m.2
  have b : (U.take i:ℝ)/w ≤ s*α := by
    rw [div_le_iff₀ (by positivity),mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg s))
    exact_mod_cast ok.take i
  have c : (U.take i:ℝ)/w ≤ (p.pending i:ℝ)/w := b.trans (a.trans d)
  exact_mod_cast (div_le_div_iff_of_pos_right (by positivity : 0 < (w:ℝ))).mp c

omit ok [Fintype I] in
lemma net (paid : U.covered p) :
    (U.gross C n w p).load w - p.load w = U.impulse w := by
  ext i
  simp only [Ledger.load,Ledger.scaled,gross,impulse,Pi.add_apply,Pi.sub_apply,
    Nat.cast_add,Nat.cast_sub (paid i)]
  ring

omit ok in
lemma linear (U : Pile A) (w : ℕ) (x : I → ℝ) :
    innerN n (U.impulse w) x =
      (need x U.back - need x U.take)/((n:ℝ)*w) := by
  rw [impulse,sub_inner,innerN,innerN,need,need]
  simp only [Ledger.scaled,div_mul_eq_mul_div,← sum_div]
  ring

end Pile

end AtgCheck.TagRoute
