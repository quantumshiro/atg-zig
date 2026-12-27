import AtgCheck.MotifProducts

/-! Pin one suffix on each whole demand word, before splitting across
templates. Pins may occupy a partial template or several entire ones. -/
noncomputable section
namespace AtgCheck.Motif.Select
open Finset
open scoped Classical

variable {n r b : ℕ}
def zeroExtend (x : Bits n) (i : ℕ) : Bool := if h : i < n then x ⟨i,h⟩ else false

def pad (h : n ≤ r*b) : Bits n ↪ (Fin r → Bits b) where
  toFun x j i := zeroExtend x (finProdFinEquiv (j,i)).val
  inj' := by
    intro x y eq
    funext k
    obtain ⟨⟨j,i⟩,e⟩ := finProdFinEquiv.surjective (Fin.castLE h k)
    have g := congrFun (congrFun eq j) i
    simp [e,zeroExtend] at g
    exact g

theorem padded (h : n ≤ r*b) (x : Bits n) (j : Fin r) (i : Fin b) :
    pad h x j i = zeroExtend x (j.val*b+i.val) := by
  simp [pad,finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]

abbrev Ends (v : Fin 2 → ℕ) := (e : Fin 2) → Bits (v e)

variable {a u : Fin 2 → ℕ} (enough : ∀ e, a e ≤ r * u e)

def splitEnd (x : Ends a) (j : Fin r) : Ends u := fun e => pad (enough e) (x e) j

lemma padded_wire (x y : Ends a) :
    ∏ j, (if splitEnd enough x j = splitEnd enough y j then (1:ℚ) else 0) =
      if x=y then 1 else 0 := by
  rw [Fintype.prod_ite_zero,prod_const_one]
  have h : (∀ j, splitEnd enough x j = splitEnd enough y j) ↔ x=y :=
    ⟨fun g => funext fun e => (pad (enough e)).injective
      (funext fun i => congrFun (g i) e),fun e _ => e ▸ rfl⟩
  simp only [h]

variable {K : Type} [Fintype K] [DecidableEq K]
variable (d : K → Fin 8 → ℕ) (c : Histogram.Code K) (p : K → ℤ)
variable (maps : Ends u → Ends u → (k : K) → Site → Chunk d k → ℤ)

def mapsAt (x y : Ends a) : Maps r d :=
  fun j => maps (splitEnd enough x j) (splitEnd enough y j)

/-- The literal local selector network equals the original two wires,
given the smaller single-template equalities at their declared width. -/
theorem occurrence
    (valid : ∀ a b : Ends u,
      (if a=b then (1:ℚ) else 0) =
        ∑ k, (2:ℚ)^p k * (∑ t, ∏ s, maps a b k s t : ℤ))
    (x y : Ends a) :
    ∑ h ∈ Histogram.profiles (Fin r) K, (2:ℚ)^Histogram.sum p h *
      tensor h d c (mapsAt enough d maps x y) =
    if x=y then 1 else 0 := by
  rw [← padded_wire enough x y]
  exact restored d c _ p _ fun _ => valid _ _

end AtgCheck.Motif.Select
