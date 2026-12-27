import AtgCheck.TagRoutePayment

/-! The physical account of a catalyst is its column and coordinate axis. Disjoint balls cannot withdraw simultaneously from the same account because each contains the positive terminal. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Traffic
open Motif
variable {Z : Type} {w m H L j : ℕ} {P : Params} {U : Rules} {D : Settings}
  {q : I → Atom} {p y r : Ledger I} {u v : I → ℕ}

namespace Station
open Neighborhood AtgCheck.Probe.Grid
variable {C : Type} (G : Grid C n N) [Fintype C] {d : ℕ}
  {f : Site C k → Site C k → Prop} {r : ℕ}


def positive (u : C × Fin k) : Site C k := (u.1,some (true,u.2))
def negative (u : C × Fin k) : Site C k := (u.1,some (false,u.2))

def axis (x y : Site C k) (h : (G.network k).catalyst x y) : C × Fin k :=
  (x.1,h.2.choose)

omit [Fintype C] in
lemma terminals {x y : Site C k} (h : (G.network k).catalyst x y) :
    positive (axis G _ _ h) = x ∧ negative (axis G _ _ h) = y :=
  ⟨Prod.ext rfl h.2.choose_spec.1.symm,Prod.ext h.1 h.2.choose_spec.2.symm⟩

def station (P : Params) (r : ℕ) (f : Site C k → Site C k → Prop) (x : Site C k) :
    Port ((G.network k).scope x r f P.M P.radius.le) (C × Fin k) P where
  axis := Sum.elim (fun _ => none) (fun j => some (axis G _ _ j.property))
  kind e := e.val.2.2
  label := by rintro (_|_) <;> rfl
  weight _ := rfl

lemma inside {x : Site C k} {z : C × Fin k}
    (h : ∃ a, (station G P r f x).axis a = some z) :
    positive z ∈ (G.network k).around x r := by
  obtain ⟨a,h⟩ := h
  rcases a with _|a
  · cases h
  have e : axis G _ _ a.property = z := Option.some.inj h
  rw [← e,(terminals G a.property).1]
  exact mem_filter.mpr ⟨mem_univ _,a.val.1.property⟩

variable [NeZero k]

def dock (P : Params) (l : ℕ) (u : (G.network k).bounded d)
    (z : Fintype.card (Site C k) ≤ (n:ℝ)*D.R) (f : Site C k → Site C k → Prop) :
    Dock (environment G P u z l f) (C × Fin k) P where
  port := station G P _ _
  anchor := positive
  inside _ _ e := inside G e

end Station
end Traffic

end AtgCheck.TagRoute
