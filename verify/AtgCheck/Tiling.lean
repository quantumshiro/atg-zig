import OAI.NumberTheory.Transcendence.TensorRate.Copy.CostReduction

/-! A translated tile and a check meet at each internal port. For a
fixed label and port every tile uses a different check. The remaining
checks contribute the external ports of that kind. -/
noncomputable section
namespace AtgCheck.Volume
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Filter MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace Topology
variable {E T C D K : Type}

structure Tiling (b : Bundle E) (T C D : Type) where
  plug : ∀ j, b.P j → (T ⊕ D ≃ C)
  height : ∀ j, b.P j → T → ℕ
  later (j) (i i' : b.P j) (t t' : T) : i' ≠ i →
    plug j i (.inl t) = plug j i' (.inl t') → height j i t < height j i t'
  size : Nonempty (T ⊕ D ≃ C)

abbrev Port (b : Bundle E) := Σ j, b.P j
abbrev Leg (b : Bundle E) (D : Type) (r : ℕ) := Port b × D × Fin r
abbrev Alpha (b : Bundle E) (D : Type) (r : ℕ) (i : Leg b D r) := b.A i.1.1
abbrev Outside (b : Bundle E) (D : Type) (r : ℕ) := ∀ i : Leg b D r, Alpha b D r i
abbrev Labels (b : Bundle E) := ∀ j, b.A j
abbrev Lines (b : Bundle E) (T : Type) (r : ℕ) := T → Fin r → Labels b
abbrev Pivot (b : Bundle E) := ∀ j, b.P j

@[instance_reducible] def cyclic (A : Type) [Fintype A] [Nonempty A] : AddCommGroup A :=
  letI : NeZero (Fintype.card A) := ⟨Fintype.card_pos.ne'⟩
  (Fintype.equivFin A).addCommGroup

def spread {b : Bundle E} {r : ℕ} (x : Lines b T r) : Tiles b T r := fun t k j _ => x t k j

def incoming (b : Bundle E) (D : Type) [Fintype D] (r : ℕ) (p : Pivot b) : Finset (Leg b D r) :=
  Finset.univ.filter fun i => i.1.2 ≠ p i.1.1

abbrev In (b : Bundle E) (D : Type) [Fintype D] (r : ℕ) (p : Pivot b) :=
  ∀ i : incoming b D r p, Alpha b D r i.val


variable {b : Bundle E}
namespace Tiling
variable (a : Tiling b T C D) {r : ℕ}

def read (x : Tiles b T r) (y : Outside b D r) (c : C) (k : Fin r) (j) (i : b.P j) : b.A j :=
  Sum.elim (fun t => x t k j i) (fun d => y (⟨j,i⟩,d,k)) ((a.plug j i).symm c)

def syndrome (x : Tiles b T r) (y : Outside b D r) : Lines b C r :=
  fun c k j => letI := cyclic (b.A j); ∑ i, a.read x y c k j i

lemma read_inside (x : Tiles b T r) (y : Outside b D r) (t : T) (k : Fin r) (j) (i : b.P j) :
    a.read x y (a.plug j i (.inl t)) k j i = x t k j i := by simp [read]

lemma read_out (x : Tiles b T r) (y : Outside b D r) (d : D) (k : Fin r) (j) (i : b.P j) :
    a.read x y (a.plug j i (.inr d)) k j i = y (⟨j,i⟩,d,k) := by simp [read]

lemma solve {x x' : Tiles b T r} {y y' : Outside b D r}
    (h : a.syndrome x y = a.syndrome x' y') (c : C) (k : Fin r) (j) (i : b.P j)
    (agree : ∀ v ≠ i, a.read x y c k j v = a.read x' y' c k j v) :
    a.read x y c k j i = a.read x' y' c k j i := by
  let := cyclic (b.A j)
  have eq : ∑ v, a.read x y c k j v = ∑ v, a.read x' y' c k j v :=
    congrFun (congrFun (congrFun h c) k) j
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (a.read x' y' c k j) (Finset.mem_univ i)] at eq
  have ht : ∑ v ∈ Finset.univ.erase i, a.read x y c k j v =
      ∑ v ∈ Finset.univ.erase i, a.read x' y' c k j v :=
    Finset.sum_congr rfl fun v hv => agree v (Finset.mem_erase.mp hv).1
  rw [ht] at eq
  exact add_left_cancel eq

end Tiling
end AtgCheck.Volume
