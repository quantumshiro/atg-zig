import AtgCheck.ProbeDirect

/-! Exact exponent arithmetic for the stage profile and the one-color shortcut. On each recursive step the fourfold volume is independent of the parent matching. -/
noncomputable section
namespace AtgCheck.Probe
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open scoped Classical Topology Real
open Filter Finset
variable {C X I : Type} {k : ℕ} {M H s t ε η δ R a b c d : ℝ}

namespace Subdivision
open Ribbon AtgCheck.Probe.Dyadic
variable {W g l : ℕ} {P : Params}

structure Counts where
  groups : ℕ
  width : ℕ
  positions : ℕ
  deriving DecidableEq

def profile (W g j : ℕ) : Counts :=
  let l := min j (stages W - 1 - j)
  if l = levels W then
    ⟨l*piece W g,g+2*l-l*piece W g,g+2*l⟩
  else ⟨g+2*(l+1)-(2+bottom W g),2+bottom W g,g+2*(l+1)⟩

lemma local_volume {r : ℕ} (h : r ≤ levels W) :
    2^(g+2*r) = (colors W g)^r *
      Ribbon.span (colors W g) (4^r*extra W g) (levels W-r) := by
  rw [pow_add,pow_mul,digit W g]
  unfold Ribbon.span
  have e : colors W g ^ (levels W + 9) =
      colors W g ^ r * colors W g ^ (levels W-r+9) := by
    rw [← pow_add,show r+(levels W-r+9)=levels W+9 by omega]
  rw [e]
  ring

lemma middle (W g : ℕ) :
    let j := levels W
    let a := profile W g j
    2^a.groups=(colors W g)^j ∧ 2^a.width=ceiling (colors W g) (extra W g) j ∧
    2^a.positions=(colors W g)^j*ceiling (colors W g) (extra W g) j := by
  have n := count W
  unfold moves at n
  have z : profile W g (levels W) = ⟨levels W*piece W g,
      g+2*levels W-levels W*piece W g,g+2*levels W⟩ := by
    rw [profile,show min (levels W) (stages W-1-levels W)=levels W by omega]
    simp
  let v := ceiling (colors W g) (extra W g) (levels W)
  have e : 2^(g+2*levels W)=(colors W g)^(levels W)*v := by
    rw [local_volume le_rfl]
    simp [Ribbon.span,v,ceiling,space]
  have u : 2^(levels W*piece W g) = (colors W g)^(levels W) := by
    rw [mul_comm,pow_mul,colors]
  have hv : 0 < v := by
    have := NeZero.pos (colors W g)
    unfold v ceiling space extra
    positivity
  have r : levels W*piece W g ≤ g+2*levels W := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [u,e]
    exact Nat.le_mul_of_pos_right _ hv
  dsimp only
  rw [z]
  refine ⟨u,?_,e⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^(levels W*piece W g) by positivity)
  dsimp only
  rw [← pow_add,Nat.add_sub_of_le r,u]
  exact e

lemma outer {j : ℕ} (h : j < stages W) (ne : j ≠ levels W) :
    let l := min j (stages W-1-j)
    let a := profile W g j
    2^a.width=4*space (colors W g) ∧
    2^a.groups*space (colors W g)=2^(g+2*l) ∧ 2^a.positions=4*2^(g+2*l) := by
  have n := count W
  unfold moves at n
  let l := min j (stages W-1-j)
  have v : l < levels W := by unfold l;omega
  have m : bottom W g ≤ g := (digits W g).1.trans (Nat.div_le_self _ _)
  have t : space (colors W g) = 2^bottom W g := by rw [space,colors,← pow_mul,bottom,mul_comm]
  dsimp only [profile]
  rw [if_neg v.ne]
  simp only [t]
  refine ⟨by rw [pow_add];rfl,?_,?_⟩
  · rw [← pow_add]
    congr 1
    omega
  · rw [show g+2*(l+1)=2+(g+2*l) by omega,pow_add]
    rfl

lemma direct (h : piece W g = 0) :
    bottom W g ≤ g ∧ g ≤ bottom W g + slack W ∧
    (∑ j : Fin (stages W), Direct.size (2^g) j) = 2^g*stages W := by
  have m := Nat.mod_add_div g (9*2^W)
  have l := Nat.mod_lt g (show 0 < 9*2^W by positivity)
  unfold piece at h
  rw [h,mul_zero,add_zero] at m
  unfold bottom slack piece
  refine ⟨by omega,by omega,?_⟩
  simp [Direct.size,mul_comm]

end Subdivision

end AtgCheck.Probe
