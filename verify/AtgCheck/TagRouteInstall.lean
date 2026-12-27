import AtgCheck.TagRouteTests

/-! Selection at the rounded old point, with the Bregman comparison at the exact old point. Neither the matching nor its padding is recomputed at the current point. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

variable {P : Params} {x y z u v : Distances n N k} {H : ℝ}

open AtgCheck.Probe.Family

namespace Tests
variable {w m g L : ℕ} {R σ : ℝ}

local instance : Laws := Laws.hwAssembled
variable [NeZero n] [NeZero N] [NeZero k] [NeZero l]
variable (A : Layout P.M n N k l)

def slack (P : Params) (k N l : ℕ) := min 1 (P.fee*P.density k N l/4)

def post (P : Params) (k N l : ℕ) (δ : ℝ) := P.density k N l * δ/8

def price (s : ℝ) (x : Distances n N k) :=
  P.padding n (A.probesFor s x).card

def installed (s : ℝ) (x : Distances n N k) := A.tested (A.probesFor s x)

lemma slack_pos : 0 < slack P k N l := lt_min zero_lt_one
  (div_pos (mul_pos P.fee_pos Params.density_pos) (by norm_num))

omit [NeZero n] [NeZero k] [NeZero N] in
lemma count (s : ℝ) (x : Distances n N k) : (A.probesFor s x).card ≤ n*N := by
  have i : Set.InjOn (fun u : Chain (Tile n N) l => u 0) ↑(A.probesFor s x) :=
    fun _ hw _ hv e => (A.proper s x).1 _ hw _ hv 0 0 e
  have d := card_le_univ ((A.probesFor s x).image (fun u => u 0))
  simpa [card_image_of_injOn i,Tile] using d

omit [NeZero k] [NeZero N] in
lemma price_le (r : P.Ready k N l δ) (s : ℝ) (x : Distances n N k) :
    price A s x ≤ 1 := by
  have h : (P.fee*N) ≤ 1 := by
    have v : (0:ℝ) ≤ 2*k*N*P.fee := mul_nonneg (by positivity) P.fee_pos.le
    linarith only [r.core,v]
  rw [price,Params.padding,div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos n))]
  have e : ((A.probesFor s x).card:ℝ) ≤ (↑(n*N:ℕ):ℝ) := Nat.cast_le.mpr (count A s x)
  rw [Nat.cast_mul] at e
  linarith only [mul_le_mul_of_nonneg_left e P.fee_pos.le,
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)]

theorem separation (r : P.Ready k N l δ) (spare : P.Spare l A.board k)
    (roots : (Fintype.card A.Root:ℝ) ≤ n*R)
    (reg : Box.Regular (P.atom : Item n N k → Atom) n H)
    (hs : 0 < s) (unit : s ≤ 1) (hx : P.Box x) (hy : P.Box y)
    (hg : 0 < g) (acc : H^3*(1/(g:ℝ)^2) ≤ slack P k N l)
    (tol : R*(1/(g:ℝ)^2) ≤ post P k N l δ)
    (ex : 1/4 < P.excess s (Mesh.round g x))
    (core : Survey.total A.core (Mesh.round g x) ≤ δ/(2*N)*n)
    (tested : Survey.total (installed A s (Mesh.round g x)) (Mesh.round g y) ≤
      post P k N l δ*n) :
    price A s (Mesh.round g x) + slack P k N l ≤ s/2 * P.D y x := by
  have a := pass _ roots hy hg tol tested
  have e := A.force r spare hs unit (Mesh.feasible hx hg)
    (lt_trans (by norm_num) ex) ((div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos n))).mpr core)
    (y:=y) (a.trans_eq (by unfold post; ring))
  change P.fee*P.density k N l/2 ≤
    s/2*P.D y (Mesh.round g x)-price A s (Mesh.round g x) at e
  have d := reg.divergence_swap hy (Mesh.feasible hx hg) (by positivity)
    (fun i => (abs_sub_comm ..).trans_le (Mesh.accuracy hx hg i))
  change P.D y (Mesh.round g x) ≤ P.D y x + _ at d
  have b : 0 < slack P k N l := slack_pos
  have j : slack P k N l ≤ P.fee*P.density k N l/4 := min_le_right ..
  linarith only [e,j,mul_le_mul_of_nonneg_left (d.trans (add_le_add le_rfl acc)) hs.le,
    mul_le_of_le_one_left b.le unit,b]

end Tests

end AtgCheck.TagRoute
