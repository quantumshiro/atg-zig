import AtgCheck.TagRouteEndpoints

/-! At the start, the only live bits are the data demands and the full unused reserve. Permutation tags read from output slots to input slots. -/
noncomputable section
namespace AtgCheck.TagRoute
open OAI.NumberTheory.HeckeWeil.Flats Euc
open OAI.NumberTheory.Transcendence Tensor Tensor.WireGeometry Schanuel TensorPrice
open AtgCheck.Probe
open scoped Classical Topology Real
open Filter Finset
variable {I X Y J : Type} {n N l k : ℕ} {s t u x y z a b c d ε δ η γ ρ ξ α β μ : ℝ}

namespace Call
open TensorRate TensorRate.Copy StageDescent
variable {F Z : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (φ : Euc.Space k →ₗᵢ[ℝ] F) (axis : Z → Fin k)
  {g w : ℕ}

variable [Fintype Z] [Fintype J]

abbrev Tags (J : Type) (g : ℕ) := J → Equiv.Perm (Fin (2^g))
abbrev Row (J Z : Type) (g w : ℕ) := J → Packet g w Z

def live (J : Type) [Fintype J] (g w : ℕ) : Cable k where
  Bit := J × (Fin (2^g) × Fin w ⊕ Z)
  endAt i b := i.2.elim (fun _ => none) (fun z => some (!b,axis z))

variable (e : Tags J g)

def assign (x : Row J Z g w) : (live axis J g w).Pins :=
  fun i b => i.2.elim
    (fun t => if b then (x i.1).input (e i.1 t.1) t.2 else (x i.1).output t.1 t.2)
    (fun z => if b then (x i.1).right z else (x i.1).left z)

lemma assigned : (cell φ axis J g w).Local ((live axis J g w).layout φ) (assign axis e) := by
  rintro s x y h ⟨j,⟨i,b⟩|z⟩ t d <;> have a := (atEnds φ axis (x j) (y j) s).mp (h j)
  · change s = 0 at d
    cases t
    · exact congrFun (congrFun (a.2.2.1 d) i) b
    exact congrFun (congrFun (a.2.1 d) (e j i)) b
  cases t
  · exact a.2.2.2.1 z d
  exact a.2.2.2.2 z d

def agree (x : Row J Z g w) := ∀ j, (x j).tag = ⇑(e j)
def active (x : Row J Z g w) := if agree e x then (1:ℤ) else 0

theorem uncut (x : Row J Z g w) :
    active e x * (live axis J g w).delta (assign axis e x) =
      ∏ j, (x j).fixed (e j) := by
  have same : (live axis J g w).equal (assign axis e x) ↔
      ∀ j, (∀ i, (x j).output i = (x j).input (e j i)) ∧ (x j).left = (x j).right :=
    ⟨fun h j => ⟨fun i => funext fun b => h (j,.inl (i,b)),funext fun z => h (j,.inr z)⟩,
      fun h u => by
        rcases u with ⟨j,⟨i,b⟩|z⟩
        · exact congrFun ((h j).1 i) b
        exact congrFun (h j).2 z⟩
  by_cases h : agree e x
  · rw [active,if_pos h,one_mul,Cable.delta,same]
    have d (j) : (x j).fixed (e j) =
        if (∀ i, (x j).output i = (x j).input (e j i)) ∧ (x j).left = (x j).right then
          (1:ℤ) else 0 := by
      rw [fixed,reserve]
      simp only [h j,true_and,ite_and]
      congr! 2
    simp only [d,prod_boole,mem_univ,forall_const]
    congr! 1
  rw [active,if_neg h,zero_mul]
  obtain ⟨j,u⟩ := not_forall.mp h
  exact (prod_eq_zero (mem_univ j) (show (x j).fixed (e j) = 0 from
    if_neg (fun p => u p.1))).symm

end Call

end AtgCheck.TagRoute
