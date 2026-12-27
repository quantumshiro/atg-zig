import AtgCheck.TagRouteFits

/-! Local protocol for an arbitrary actual ball with finite table advice. Every histogram, including all corrections, satisfies the same contract at the unrounded prices. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Motif
local instance : Laws := Laws.hwAssembled
variable {D E : Type} {B : Ball X D E} {x y : D → ℝ} {h q : ℕ}

open Picture
variable [Fintype X] [Fintype D] [Fintype E]
  {s m H L : ℕ} {C : ℝ}

structure Trial (B : Ball X D E) (y : D → ℝ) (h q s m L H : ℕ) (C ρ : ℝ) where
  positive : 0 < q
  ready : Ready h q s m L H C ρ
  room : (drawing B h y).Room q s
  bad : (drawing B h y).Failed (Chart.view B) h
  book : (drawing B h y).Book q m
  sound : book.Sound (Chart.view B) s L H ρ

theorem choose [Nontrivial X] (r : Ready h q s m L H C ρ) (small : Small B h q s b)
    (hp : 0 < h) (hq : 0 < q) (nn : 0 ≤ y) (cap : ∀ i, y i ≤ b)
    (d : toll D/h < B.discrepancy y) :
    Nonempty (Trial B y h q s m L H C ρ) := by
  have bad := Chart.bad nn hp d
  have room := small.room hp nn cap
  obtain ⟨G,ok⟩ := r.book small.sites small.pairs small.links room bad
  exact ⟨⟨hq,r,room,bad,G,ok⟩⟩

namespace Trial
variable (U : Trial B y h q s m L H C ρ)

def record {n : ℕ} (w : U.book.Orders n) :=
  Chart.unroll (U.book.record ρ n (Histogram.counts w))

theorem saves (x0 : 0 ≤ x) (y0 : 0 ≤ y) (err : ∀ i, |x i-y i| ≤ 1/(h:ℝ))
    (w : U.book.Orders n) : Saves (U.record w) B x h s (q*m*n) C :=
  Chart.saves (U.sound.saves U.bad (Chart.fit x0 y0 U.bad.pos err)
    U.room U.positive U.ready.code w)

theorem nonempty : Nonempty U.book.Token := by
  by_contra! e
  let f : (drawing B h y).Target q m := fun _ _ _ _ => false
  have a := U.sound.eq f
  rw [sum_eq_zero (fun i _ => isEmptyElim i)] at a
  have g : (drawing B h y).task q m f = 1 := by simp [task,tpow,Stamp.ask,f]
  exact one_ne_zero (g.symm.trans a)

theorem any (n : ℕ) : Nonempty (U.book.Orders n) :=
  ⟨fun _ => Classical.choice U.nonempty⟩

end Trial

end Motif

end AtgCheck.TagRoute
