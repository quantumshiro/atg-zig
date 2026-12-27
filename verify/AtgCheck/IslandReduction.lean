import AtgCheck.IslandStartup
import AtgCheck.StageDescentChain

/-! Link the §10 substitution certificate, the packet program
and the first §14 stage directly at the same precision. -/
noncomputable section
namespace AtgCheck.Islands
open Finset
open scoped Classical

open Tasks.Panel Substitution
open OAI.NumberTheory.HeckeWeil.Flats

structure Reduction (z : ℕ) (x y : ℚ) where
  n : ℕ
  f : ℕ → ℚ
  start : f 0=x
  finish : f n=y
  count : n ≤ Halving.Scale.power z
  p : ℕ → Substitution.Parameters
  prec : ∀ i<n, (p i).z=2*z
  size : ℕ → ℕ
  paths : ∀ i, Fin (size i) → Path (p i)
  amount : ∀ i, Fin (size i) → ℤ
  input : ∀ i<n, f i=contract (paths i) (amount i) Path.exactValue
  output : ∀ i<n, f (i+1)=contract (paths i) (amount i) Path.kept
  budget : ∀ i<n, (∑ j, |(amount i j:ℝ)|) ≤ (2:ℝ)^((p i).b*(p i).U)

theorem Reduction.near {z : ℕ} {x y : ℚ} (r : Reduction z x y) : Near z x y := by
  simpa only [r.start,r.finish] using Halving.Scale.contraction r.f r.count r.p r.prec r.size r.paths r.amount
    r.input r.output r.budget

open StageDescent
open OAI.NumberTheory.Transcendence Tensor
variable {X I F : Type} [Fintype I] [Finite X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {L : Layout F X} {g : Geometry} {p : StageDescent.Parameters} {n d r : ℕ}

def launch (x : X → ℚ) (t : X → I → Descriptor d r)
    (s : ∀ u, Reduction (2048*p.E) (x u) (result (panel (t u))))
    (f : ℕ → X → ℝ) (first : ∀ u, f 0 u = stage (t u))
    (next : ∀ i, i<n → Step L g p i (f i) (f (i+1))) :
    Run L g p n (fun u => (x u:ℝ)) (f n) where
  value := f
  initial u := by rw [first,exact_sum];exact bridge (s u).near
  step := next
  done := rfl

end AtgCheck.Islands
