import AtgCheck.RoundEntropy

/-! Count all accepting paths including duplicate signs. Injectivity
only asserts uniqueness of the auxiliary records once the actual
choices are fixed. -/
noncomputable section
namespace AtgCheck.Halving.Scale
open Filter Finset
open scoped Topology
variable {h j b n m u v l k a x y z c r S N C K L : ℕ}
open Asymptotics

theorem path_count {I : Type} [Fintype I] (encode : I → (Fin n → Bool))
    (injective : Function.Injective encode) :
    Nat.clog 2 (Fintype.card I) ≤ n := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).2
  simpa using Fintype.card_le_of_injective encode injective

structure Sizes where
  count : ℕ
  start : ℕ
  rounds : ℕ
  active : ℕ
  cuts : ℕ
  histories : ℕ
  exterior : ℕ
  terms : ℕ
  paths : ℕ

namespace Sizes
variable (s : Sizes)

def final : ℝ := (s.start:ℝ)/power s.rounds
def auxiliary : ℕ := s.exterior+(s.cuts+s.histories)
def gap : ℝ := (s.auxiliary:ℝ)+s.terms

structure Fits (h L : ℕ) : Prop where
  large : 64≤unit h
  pos : h≠0
  depth : s.rounds≤Scale.rounds h L
  start : s.count ≤ s.start
  minimum : power (9*h) ≤ s.count^10
  ext : s.exterior ≤ power (h/2)
  hist : s.histories*upper h 70 ≤ s.count
  cut : s.cuts*upper h 30 ≤ s.count
  live : (s.active:ℝ) ≤ s.final
  encode : Nat.clog 2 s.paths ≤ s.active+s.auxiliary+s.terms

theorem bits (ok : s.Fits h L) : s.auxiliary*upper h 10 ≤ s.count :=
  overhead (Scale.exterior ok.large ok.pos ok.minimum ok.ext) ok.cut ok.hist

theorem total (ok : s.Fits h L) :
    (Nat.clog 2 s.paths:ℝ) ≤ s.final + s.gap := by
  have t := Nat.cast_le (α:=ℝ) |>.mpr ok.encode
  simp only [Nat.cast_add] at t
  rw [gap]
  linarith only [t,ok.live]

theorem bound (t : ℕ → Sizes) (L : ℕ) (fits : ∀ᶠ h in atTop, (t h).Fits h L)
    (terms : (fun h => ((t h).terms:ℝ)) =o[atTop] (fun h => (t h).final)) :
    (fun h => (t h).gap) =o[atTop] (fun h => (t h).final) ∧
    ∀ᶠ h in atTop, (Nat.clog 2 (t h).paths:ℝ) ≤ (t h).final + (t h).gap := by
  refine ⟨IsLittleO.add ?_ terms,fits.mono fun _ ok => total _ ok⟩
  apply negligible (fun h => (t h).auxiliary) (fun h => (t h).count)
    (fun h => (t h).rounds) _ L
  filter_upwards [fits] with h ok
  refine ⟨ok.depth,?_,bits _ ok⟩
  rw [final,div_mul_cancel₀ _ (by exact_mod_cast (positive _).ne')]
  exact_mod_cast ok.start

end Sizes
end AtgCheck.Halving.Scale
