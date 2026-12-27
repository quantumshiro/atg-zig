import AtgCheck.TagRouteRules

/-! A bounded-incidence family of scopes. Its physical extents contain a designated endpoint of each variable demand, so disjoint extents prevent double consumption. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Rules
open Motif
variable {U : Rules} {D : Settings} {w : ℕ}

variable [Fintype J] {A : J → Scope I} {q : I → Atom} {x y : I → ℝ}
  {r : ℕ} {R : ℝ}

structure Local (S : Scope I) (q : I → Atom) (r : ℕ) (b : ℝ) : Prop where
  many : Nontrivial S.X
  sites : Fintype.card S.X ≤ r
  pairs : Fintype.card S.D ≤ r
  links : Fintype.card S.E ≤ r
  costs : ∀ i, S.ball.length i ≤ b
  bounds : ∀ x, Family.Box q x → ∀ i, 0 ≤ S.values x i ∧ S.values x i ≤ b

structure Environment (A : J → Scope I) (q : I → Atom) (n r : ℕ) (b R : ℝ) where
  extent : J → Finset J
  endAt : I → J
  touch : ∀ i j, (A j).watches i → endAt i ∈ extent j
  span : ∀ j, (extent j).card ≤ r
  overlap : ∀ x, (Harvest.watch extent x).card ≤ r
  count : (Fintype.card J:ℝ) ≤ n*R
  local_bounds : ∀ j, Local (A j) q r b

variable {S : Scope I}
local instance : Laws := Laws.hwAssembled

lemma Local.bound (h : Local S q r b) (hx : Family.Box q x) (hb : 0 < b) :
    S.test x ≤ b := by
  obtain ⟨p,g⟩ := S.ball.zero (x:=S.values x) hb.le
    (fun i => (abs_of_nonneg (h.bounds x hx i).1).le.trans (h.bounds x hx i).2)
  exact S.ball.test_le g

lemma Local.small (h : Local S q U.r U.b) (v : U.Valid D) :
    Small S.ball U.h U.q U.s U.b :=
  ⟨h.sites.trans v.room,h.pairs.trans v.room,h.links.trans v.room,
    (Nat.mul_le_mul_right _ h.pairs).trans v.area,h.costs,v.rise⟩

lemma Local.bad (h : Local S q U.r U.b) (v : U.Valid D)
    (a : U.ε < S.test x) : Picture.toll S.D/U.h < S.test x := by
  refine lt_of_le_of_lt (le_trans ?_ v.failed) a
  rw [Picture.toll]
  exact div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.pairs) (by norm_num)) le_rfl) (by positivity)

lemma close (S : Scope I) (e : 0 ≤ ε) (h : ∀ i, |x i-y i| ≤ ε)
    (j : S.D) : |S.values x j-S.values y j| ≤ ε := by
  rw [Scope.values,Scope.values]
  cases S.key j with
  | inl i => exact h i
  | inr c => simpa using e

end Rules

end AtgCheck.TagRoute
