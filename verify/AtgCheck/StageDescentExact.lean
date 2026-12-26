import OAI.NumberTheory.Transcendence.Shared.Batcher
import AtgCheck.StageDescentSIMD

noncomputable section
namespace AtgCheck.StageDescent
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open Finset Filter
open scoped Classical Topology

/-! Exact low-height evaluation via OpenAI's bitonic comparator log.
The verifier tests tags against positions and payloads against input.
No auxiliary witnesses remain free after a successful check. -/

namespace Exact
open Batcher
variable {b : ℕ} {A : Type} [LinearOrder A]

abbrev Tag (b : ℕ) := Fin (2^b)
abbrev Row (b : ℕ) (A : Type) := Tag b ×ₗ A
abbrev Trace (b : ℕ) (A : Type) := Fin ((layers b).length+1) → Wires b (Row b A)

def rows (t : Wires b (Tag b)) (y : Wires b A) : Wires b (Row b A) :=
  fun i => toLex (t i,y i)

def correct (t : Wires b (Tag b)) (x y : Wires b A) :=
  Function.Bijective t ∧ ∀ i, y i = x (t i)

def accepts (t : Wires b (Tag b)) (x y : Wires b A) (v : Trace b A) :=
  (v 0 = rows t y ∧ ∀ i : Fin (layers b).length,
    v i.succ = advance (v i.castSucc) ((layers b).get i)) ∧ v (Fin.last _) = rows id x

variable {t : Wires b (Tag b)} {x y : Wires b A}

theorem check : Batcher.sort b true (rows t y) = rows id x ↔ correct t x y := by
  constructor
  · intro e
    have he := Batcher.sort_perm b true (rows t y)
    rw [e] at he
    have sur : Function.Surjective t := by
      intro i
      obtain ⟨j,hj⟩ := List.mem_ofFn.mp (he.mem_iff.mp
        (List.mem_ofFn.mpr ⟨i,rfl⟩ : rows id x i ∈ List.ofFn (rows id x)))
      exact ⟨j,congrArg (fun r => (ofLex r).1) hj⟩
    refine ⟨(Fintype.bijective_iff_surjective_and_card t).mpr ⟨sur,rfl⟩,fun i => ?_⟩
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp (he.mem_iff.mpr
      (List.mem_ofFn.mpr ⟨i,rfl⟩ : rows t y i ∈ List.ofFn (rows t y)))
    have e1 : j = t i := congrArg (fun r => (ofLex r).1) hj
    rw [← e1]
    exact congrArg (fun r => (ofLex r).2) hj.symm
  rintro ⟨ht,h⟩
  have e : rows t y = rows id x ∘ t := by ext i; simp [rows,h]
  have p := Equiv.Perm.ofFn_comp_perm (Equiv.ofBijective t ht) (rows id x)
  have he := (Batcher.sort_perm b true (rows t y)).trans (show
      (List.ofFn (rows t y)).Perm (List.ofFn (rows id x)) from by rw [e]; exact p)
  apply List.ofFn_injective
  apply he.eq_of_pairwise' (r := (· ≤ ·))
  · exact List.pairwise_ofFn.mpr fun _ _ hij => Batcher.sort_monotone _ _ hij.le
  exact List.pairwise_ofFn.mpr fun _ _ hij => Prod.Lex.le_iff.mpr (Or.inl hij)

theorem unique : (∃! v, accepts t x y v) ↔ correct t x y := by
  rw [← check]
  constructor
  · rintro ⟨v,⟨h,e⟩,_⟩
    rwa [(eq_logbook_iff ..).mpr h,logbook_last] at e
  intro e
  exact ⟨logbook (rows t y), ⟨(eq_logbook_iff ..).mp rfl, (logbook_last _).trans e⟩,
    fun _ h => (eq_logbook_iff ..).mpr h.1⟩

/-- Disabled calls have only the identity address list and zero words. -/
theorem inactive [Zero A] : ∃! v, accepts (b:=b) id (0 : Wires b A) 0 v :=
  unique.mpr ⟨Function.bijective_id,fun _ => rfl⟩

theorem size {u : ℕ} (hu : b ≤ u) (width : ℕ) :
    (layers b).length * (2^b*width) ≤ u^2*(2^b*width) :=
  Nat.mul_le_mul_right _ ((length_layers b).trans (Nat.pow_le_pow_left hu _))

end Exact
end AtgCheck.StageDescent
