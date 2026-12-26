import AtgCheck.RouteRequest
import AtgCheck.CircuitHeight

/-! Unfactored input to Lemma 17.1. Slices are actual products
of rectangular endpoint maps, diagonal coordinate projections and
combined steps. No certificate variables or mixed radices occur in
the definition of this tensor. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open Radix Event AtgCheck.Circuit
variable {K A V : Type}
open Bank
namespace Space
variable (S : Space J K) {r t : ℕ} {T : Labels (Letters r t)} {single : Bool}

structure Presentation (S : Space J K) (A : Type) (T : Labels (Letters r t)) where
  input : Matrix (S.Store A) T.Endpoint ℂ
  out : Matrix T.Endpoint (S.Store A) ℂ
  read : Letters r t → Matrix (S.Store A) (S.Store A) ℂ
  correction : Letters r t → Matrix (S.Store A) (S.Store A) ℂ
  project : ∀ i, A → T.alphabet i

def chronological (r t : ℕ) : List (Letters r t) :=
  (List.ofFn Sum.inl) ++ (List.ofFn Sum.inr)

namespace Presentation
variable {S} (D : Presentation S A T)

def step (i : Letters r t) := D.read i + D.correction i

variable [Fintype J] in
def projection (y : T.String) (i : Letters r t) : Matrix (S.Store A) (S.Store A) ℂ :=
  Matrix.diagonal (fun m => if y i = D.project i m.2.2.2 then 1 else 0)

def Rules (single : Bool) := ∀ i, S.Read single i (D.read i)

def value (single : Bool) (i : Letters r t) (q : S.Request A) :=
  if h : ∃ y x, S.request single i y x = some q then
    D.read i h.choose h.choose_spec.choose
  else 0

lemma by_key (rules : D.Rules single) (i : Letters r t) (y x : S.Store A) (q : S.Request A)
    (eq : S.request single i y x = some q) : D.value single i q = D.read i y x := by
  have h : ∃ y x, S.request single i y x = some q := ⟨y,x,eq⟩
  rw [value,dif_pos h]
  exact (rules i).tied _ _ _ _ (h.choose_spec.choose_spec.trans eq.symm)

variable [Fintype J] [Fintype K] [Fintype A]

def factors (y : T.String) (i : Letters r t) := D.projection y i * D.step i

def slice (y : T.String) :=
  D.out * ((chronological r t).reverse.map (D.factors y)).prod * D.input

def tensor (x : T.Entry) :=
  D.slice (T.recorded x) (T.endpoint true x) (T.endpoint false x)

lemma factor_entry (y : T.String) (i : Letters r t) (u v : S.Store A) :
    D.factors y i u v = if y i = D.project i u.2.2.2 then
      D.read i u v + D.correction i u v else 0 := by
  rw [factors,projection,Matrix.diagonal_mul]
  unfold step
  split <;> simp

structure Bounds (s H : ℝ) : Prop where
  scale : 1 ≤ H
  input : Bounded D.input H
  out : Bounded D.out H
  read : ∀ i, Bounded (D.read i) H
  correction : ∀ i, Bounded (D.correction i) H
  rank : ∀ i, ((D.correction i).rank:ℝ) ≤ allowance (S.Store A) s

abbrev Row (i : Letters r t) := Fin (D.correction i).rank

abbrev Variables :=
  (S.Store A × T.Endpoint) ⊕ (T.Endpoint × S.Store A) ⊕
    (Letters r t × S.Request A) ⊕
    (Σ i, S.Store A × D.Row i) ⊕ (Σ i, D.Row i × S.Store A)

def assigned (single : Bool) : D.Variables → ℂ
  | .inl (u,v) => D.input u v
  | .inr (.inl (u,v)) => D.out u v
  | .inr (.inr (.inl (i,q))) => D.value single i q
  | .inr (.inr (.inr (.inl ⟨i,u,v⟩))) => (AtgCheck.Circuit.factors (D.correction i)).left u v
  | .inr (.inr (.inr (.inr ⟨i,u,v⟩))) => (AtgCheck.Circuit.factors (D.correction i)).right u v

lemma norm {H : ℝ} (h : D.Bounds s H) (single : Bool) :
    ∀ z, ‖D.assigned single z‖ ≤ H := by
  rintro (⟨u,v⟩|⟨u,v⟩|⟨i,q⟩|⟨i,u,v⟩|⟨i,u,v⟩)
  · exact h.input.entry u v
  · exact h.out.entry u v
  · rw [assigned,value]
    split
    · exact (h.read i).entry _ _
    rw [norm_zero]
    exact le_trans zero_le_one h.scale
  · exact (((AtgCheck.Circuit.factors _).bounds (h.correction i) h.scale).1).entry _ _
  exact (((AtgCheck.Circuit.factors _).bounds (h.correction i) h.scale).2).entry _ _

end Presentation
end Space
end AtgCheck.Route
