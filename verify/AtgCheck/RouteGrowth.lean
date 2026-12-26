import AtgCheck.RouteSharp
import AtgCheck.S16Growth

/-! Vary the alphabets, dimensions, and matrices along any scale
of natural numbers tending to infinity. The count of scalars needs
no separate polynomial assumption. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open Radix Event AtgCheck.Circuit
variable {K A V : Type}
open Bank AtgCheck.Transfer.Growth Asymptotics

structure Sample where
  J : Type
  K : Type
  A : Type
  [indices : Fintype J]
  [slot : Fintype K]
  [aux : Fintype A]
  [slotNonempty : Nonempty K]
  [auxNonempty : Nonempty A]
  r : ℕ
  t : ℕ
  labels : Labels (Letters r t)
  format : Space J K
  input : format.Presentation A labels
  H : ℝ

attribute [instance] Sample.indices Sample.slot Sample.aux Sample.slotNonempty Sample.auxNonempty

namespace Sample
variable (D : Sample)

def N := D.format.N D.A
def nD := D.format.nD
def m := Fintype.card D.J
def count := D.r + D.t
def coeff := mass (Fintype.card (D.format.Store D.A)) D.count
def degree := 2*D.count + 2
def bitsH := Real.logb 2 (1 + D.coeff)

lemma nD_bounds : 0 ≤ D.nD ∧ D.nD ≤ D.N := by
  constructor
  · exact bits_nonneg _
  have : Nonempty D.format.Followers := ⟨fun i => ⟨0,D.format.pos i⟩⟩
  unfold N Space.N Space.Store nD Space.nD
  rw [bits_prod,bits_pi,Fintype.sum_bool]
  exact le_trans (le_add_of_nonneg_left (bits_nonneg _))
    (le_add_of_nonneg_right (bits_nonneg _))

lemma height : 0 ≤ D.bitsH ∧ D.bitsH ≤ 2 * ((D.count:ℝ)+1) * (D.N+1) := by
  have : Nonempty D.format.Followers := ⟨fun i => ⟨0,D.format.pos i⟩⟩
  exact ⟨Real.logb_nonneg (by norm_num)
      (le_add_of_nonneg_right (Nat.cast_nonneg _)),mass_bits (D.format.Store D.A) D.count⟩

end Sample

namespace Series
variable (L : Scale) (ε : ℝ) (D : ℕ → Sample)

def level (i : ℕ) := L.n i ^ ε
def negligible :=
  (fun i => (1+((D i).m:ℝ))*Real.logb 2 (L.n i)) =o[atTop] (fun i => (D i).nD)

structure Control : Prop where
  exponent : 0 < ε
  memory : Poly L (fun i => (D i).N)
  smooth : ∃ p : ℕ, ∀ᶠ i in atTop, (D i).format.Smooth (L i ^ p)
  scarcity : negligible L D

variable {L ε D}

theorem tending (positive : 0 < ε) : Tendsto (level L ε) atTop atTop :=
  (scales positive).comp L.tends

theorem polynomial (L : Scale) (ε : ℝ) : Poly L (level L ε) := by
  obtain ⟨n,h⟩ := exists_nat_gt ε
  refine ⟨n,?_⟩
  filter_upwards [L.large 1] with i hi
  rw [level,abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
    ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hi h.le

lemma log_lower {u : ℝ} (h : 3 ≤ u) : 1 ≤ Real.logb 2 u := by
  have e := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by norm_num : (0:ℝ)<2) (show 2 ≤ u by linarith)
  rw [Real.logb_self_eq_one (by norm_num)] at e
  exact e

lemma Control.scalars (h : Control L ε D) :
    Poly L (fun i => ((D i).m : ℝ)+2) := by
  apply (h.memory.add (Poly.const L 1)).le
  filter_upwards [L.large 3,h.scarcity.bound zero_lt_one] with i big le
  obtain ⟨nonnegative,size⟩ := (D i).nD_bounds
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg nonnegative,one_mul] at le
  refine ⟨by positivity,?_⟩
  have base := le_mul_of_one_le_right
    (show 0 ≤ 1 + ((D i).m:ℝ) by positivity) (log_lower big)
  linarith only [base.trans ((le_abs_self _).trans le),size]

theorem Control.growth (h : Control L ε D) :
    ∃ a e p : ℕ, ∀ᶠ i in atTop, (D i).format.Growth (L i) a e p (level L ε i) := by
  obtain ⟨a,ha⟩ := h.scalars
  obtain ⟨e,he⟩ := polynomial L ε
  obtain ⟨p,hp⟩ := h.smooth
  refine ⟨a,e,p,?_⟩
  filter_upwards [L.large 3,ha,he,hp] with i big count order prime
  exact ⟨big,(le_abs_self _).trans order,(le_abs_self _).trans count,prime⟩

end Series
end AtgCheck.Route
