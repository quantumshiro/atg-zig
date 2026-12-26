import AtgCheck.AppChain
import AtgCheck.AppCompensate
import AtgCheck.AppCharacters

/-! Gathering the endpoint words costs at most two copies of the cost
of gathering all the symbols once, independent of the chain length. -/
noncomputable section
namespace AtgCheck.Abelian
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical
open Finset
variable {K E C D J X Y : Type} [Field K]


variable {I : Type} {A : I → Type} [Fintype I] [AddCommGroup C] [∀ i, AddCommGroup (A i)]
  [∀ i, Fintype (A i)] (f : ∀ i, C →+ A i) (sep : Separates f) (x : I → E)
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (p : Price K E) (hp : p.d = dist) (v : E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] [NormedAddCommGroup E] in
lemma subtracts : Subtracts (symbols f sep x) := by
  intro s a b c d h l
  simp only [sees_symbols] at h l ⊢
  intro i e
  rw [map_sub,map_sub,h _ e,l _ e]

include hp in
lemma one_cost (a b : E) :
    p.width (Sum.elim (fun _ : Unit => a) (fun _ : Unit => b)) -
      p.width (fun _ : Unit => a) = dist a b := by
  have e : univ.image (Sum.elim (fun _ : Unit => a) (fun _ : Unit => b)) = {a,b} := by
    ext y
    simp [Sum.exists,eq_comm]
  rw [width p hp,width p hp,e,W_pair]
  simp

variable [Fintype C]

def sumLayers (n : ℕ) (c : Fin n → C) := ∑ i, c i

def endWord (n : ℕ) (k : Bool) (c : C × (Fin n → C)) : C :=
  if k then c.1 + sumLayers n c.2 else c.1

abbrev track (n : ℕ) := layers (symbols f sep x) v n

include hp in
theorem gather [Infinite K] (n : ℕ) :
    p ((holder (track f sep x v n) 0 (heightAt v n) (sumLayers n)).obj K) ≤
      p ((chain (symbols f sep x) v n).obj K) +
        2 * ∑ i, ‖x i‖ * bits (A i) := by
  let dest := ends 0 (heightAt v n)
  let a (i : Bool × I) (_ : Unit) := x i.2 + dest i.1
  let b (i : Bool × I) (_ : Unit) := dest i.1
  let j (i : Bool × I) (u : C × (Fin n → C)) := f i.2 (endWord n i.1 u)
  have cost (i : Bool × I) : p.width (Sum.elim (a i) (b i)) - p.width (a i) = ‖x i.2‖ := by
    rw [one_cost p hp]
    simp
  apply le_trans (Ket.batch (D := fun i : Bool × I => A i.2) _ _ p a b j univ ?_ ?_)
  · simp_rw [cost]
    rw [Fintype.sum_prod_type,Fintype.sum_bool,two_mul]
  · rintro ⟨k,i⟩ _ _ u w h
    rw [sees_chain] at h
    cases k
    · have z : (symbols f sep x).sees (x i) u.1 w.1 := by
        simpa [a,dest,ends] using h.1.1
      exact (sees_symbols ..).mp z i rfl
    exact (sees_symbols ..).mp (h.1.2 (x i) rfl) i rfl
  intro t u w h votes
  rw [sees_holder]
  rw [sees_chain] at h
  exact ⟨⟨fun e => sep (funext fun i => votes (false,i) (mem_univ _) () e),
    fun e => sep (funext fun i => votes (true,i) (mem_univ _) () e)⟩,h.2⟩

def sites (n : ℕ) (i : Fin n × I) : E := x i.2 + heightAt v i.1.val

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E]
  [Fintype C] in
theorem split_total [IsAlgClosed K] (n : ℕ) :
    Factors (track f sep x v n) (sumLayers n) (sites x v n) K := by
  intro χ z law
  obtain ⟨g,hg⟩ := character f sep χ z law
  refine ⟨fun i u => g i.2 (u i.1 i.2), ?_, ?_⟩
  · intro i u w h
    exact congrArg (g i.2) (h i.1 (x i.2) rfl i.2 rfl)
  intro d
  rw [Fintype.prod_prod_type]
  change (∏ k, ∏ i, g i (f i (d k))) = _
  simp_rw [hg]
  unfold sumLayers
  induction (univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp [z]
  | @insert i s hi ih => rw [prod_insert hi,sum_insert hi,law,ih]

end AtgCheck.Abelian
