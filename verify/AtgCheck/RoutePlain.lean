import AtgCheck.RouteWidth

/-! The unrestricted circuit in §17.1, before imposing rank or
access hypotheses. One independent variable per matrix entry gives
the smaller degree r+2 and coefficient mass at most d^(r+1). -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open Radix Event AtgCheck.Circuit
variable {K A V : Type}
open AtgCheck.Laurent
variable {M : Type} {T : Labels I} {H : ℝ}

structure Plain (M : Type) (T : Labels I) where
  input : Matrix M T.Endpoint ℂ
  out : Matrix T.Endpoint M ℂ
  step : I → Matrix M M ℂ
  project : ∀ i, M → T.alphabet i

namespace Plain
variable (D : Plain M T)

abbrev Variables (M : Type) (T : Labels I) :=
  (M × T.Endpoint) ⊕ (T.Endpoint × M) ⊕ (I × M × M)

def gate (i : I) : Gate M (Variables M T) T.Entry where
  read y x := some (.inr (.inr (i,y,x)))
  rank := 0
  left _ k := Fin.elim0 k
  right k _ := Fin.elim0 k
  seen x u := decide (T.recorded x i = D.project i u)

def product (l : List I) : Scheme M (Variables M T) T.Entry where
  start u x := .inl (u,T.endpoint false x)
  finish x u := .inr (.inl (T.endpoint true x,u))
  stages := l.map D.gate

def assignment : Variables M T → ℂ
  | .inl (u,x) => D.input u x
  | .inr (.inl (x,u)) => D.out x u
  | .inr (.inr (i,v,u)) => D.step i v u

lemma entry {R : Type} [CommSemiring R] (z : Variables M T → R)
    (x : T.Entry) (i : I) (u v : M) :
    (D.gate i).step z x u v =
      if T.recorded x i = D.project i u then z (.inr (.inr (i,u,v))) else 0 := by
  rw [Gate.step,Matrix.of_apply,Gate.extra,Matrix.mul_apply]
  have : IsEmpty (Fin (D.gate i).rank) := inferInstanceAs (IsEmpty (Fin 0))
  rw [Finset.sum_of_isEmpty]
  simp [Gate.block,gate]

variable [Fintype M]

lemma layer_budget (base l : List I) (x : T.Entry) (u : M) :
    Budget ((D.product base).layers MvPolynomial.X x (l.map D.gate) u)
      (l.length+1) (Fintype.card M ^ l.length) := by
  induction l generalizing u with
  | nil => simpa only [List.map_nil,Scheme.layers,List.length_nil,pow_zero]
      using Budget.atom ((D.product base).start u x)
  | cons i l ih =>
    have k (v : M) : Budget ((D.gate i).step MvPolynomial.X x u v) 1 1 := by
      rw [D.entry]
      split
      · exact Budget.atom _
      exact Budget.zero
    have h := Budget.sum fun v => (k v).mul (ih v)
    rw [List.map_cons,Scheme.layers]
    exact h.mono (by simp;omega) (by simp [pow_succ'])

lemma budget (l : List I) (x : T.Entry) :
    Budget ((D.product l).polynomials x) (l.length+2) (Fintype.card M^(l.length+1)) := by
  have h := Budget.sum fun v =>
    (Budget.atom ((D.product l).finish x v)).mul (D.layer_budget l l x v)
  exact h.mono (by omega) (by simp [pow_succ'])

end Plain
end AtgCheck.Route
