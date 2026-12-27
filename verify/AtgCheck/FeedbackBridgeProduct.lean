import AtgCheck.FeedbackBridgeDecoder

/-! Compose signed local truth tables without ever constructing the
truth table on the union of their inputs. Registers 0–3 are reused for
each lookup, 4 and 5 accumulate the product, 6 and 7 compute XOR. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset StageDescent.Series
open scoped Classical Topology

namespace Product
open Gate
variable {k l : ℕ}

structure Factor (k l : ℕ) where
  pins : Fin l → Fin k
  rule : Word l → ℤ
  bounded : ∀ x, |rule x| ≤ 1

def value (r : Bits) := sign (r 4) (r 5)

def reset : List (Step k) := [(0,.fixed false),(1,.fixed false)]

def combine : List (Step k) :=
  [(4,.meet 4 0),(6,.join 5 1),(7,.meet 5 1),(7,.neg 7),(5,.meet 6 7)]

def test (f : Factor k l) := Projection.pull f.pins (Lookup.table f.rule)
def emit (f : Factor k l) := reset ++ (test f).gates ++ combine
def cost (l : ℕ) := (3*l+3)*2^l+7

theorem merge (x : Word k) (r : Bits) :
    value (after x r combine) = value r * sign (r 0) (r 1) := by
  simp [combine,after,next,eval,Function.update,value]
  cases r 4 <;> cases r 5 <;> cases r 0 <;> cases r 1 <;> decide

theorem writes (f : Factor k l) : (test f).top ≤ 3 :=
  (Projection.top _ _).trans (Lookup.registers _)

theorem memory (x : Word k) (r : Bits) (gs : List (Step k)) (i : ℕ)
    (none : ∀ g ∈ gs, g.1 ≠ i) : after x r gs i = r i := by
  induction gs generalizing r with
  | nil => rfl
  | cons a gs ih =>
    rw [after,List.foldl_cons,←after,ih _ (fun g h => none g (List.mem_cons_of_mem _ h))]
    exact Function.update_of_ne (none a (by simp)).symm _ _

theorem preserve (x : Word k) (r : Bits) (f : Factor k l) (i : ℕ) (h : 3 < i) :
    after x r (test f).gates i = r i := by
  apply memory
  intro g hg
  have a := writes f
  unfold Circuit.top at a
  have b := (Finset.le_sup (f:=fun v : Step k => max v.1 v.2.top)
    (List.mem_toFinset.mpr hg)).trans (le_of_max_le_right a)
  exact ne_of_lt ((le_of_max_le_left b).trans_lt h)

theorem single (x : Word k) (r : Bits) (f : Factor k l) :
    value (after x r (emit f)) = value r * f.rule (x ∘ f.pins) := by
  rw [emit,Lookup.append,Lookup.append,merge]
  let u := after x r reset
  have saved : value (after x u (test f).gates) = value r := by
    rw [value,preserve _ _ _ 4 (by decide),preserve _ _ _ 5 (by decide)]
    simp [u,reset,after,next,Function.update,value]
  rw [saved]
  apply congrArg (value r * ·)
  obtain ⟨p,n⟩ := Lookup.all f.rule (x ∘ f.pins) u univ.toList
  have a : u 0 = false ∧ u 1 = false := by simp [u,reset,after,next,eval,Function.update]
  simp only [mem_toList,mem_univ,true_and,a.1,a.2,Bool.false_eq_true,false_or] at p n
  change sign (after x u (test f).gates 0) (after x u (test f).gates 1) = _
  simp only [test,Projection.pull,Lookup.table,Projection.run,sign,p,n]
  have := abs_le.mp (f.bounded (x ∘ f.pins))
  split_ifs <;> omega

def circuit (fs : List (Factor k l)) : Circuit k :=
  ⟨(4,.fixed true) :: fs.flatMap emit,4,5⟩

def scores (x : Word k) (fs : List (Factor k l)) :=
  (fs.map fun f => f.rule (x ∘ f.pins)).prod

theorem run (x : Word k) (fs : List (Factor k l)) (r : Bits) :
    value (after x r (fs.flatMap emit)) = value r * scores x fs := by
  induction fs generalizing r with
  | nil => simp [after,scores]
  | cons f fs ih =>
    rw [List.flatMap_cons,Lookup.append,ih,single]
    simp [scores,mul_assoc]

theorem exact (x : Word k) (fs : List (Factor k l)) :
    (circuit fs).answer x = scores x fs := by
  let r := next x (fun _ => false) (4,.fixed true)
  change value (after x r (fs.flatMap emit)) = _
  rw [run,show value r = 1 by simp [value,r,next,eval,sign],one_mul]

theorem length (fs : List (Factor k l)) :
    (circuit fs).gates.length ≤ cost l * fs.length + 1 := by
  apply Nat.add_le_add_right _ 1
  refine Lookup.flat (fun f => ?_) _
  simp only [emit,test,Projection.pull,List.length_append,List.length_map]
  have h := Lookup.gates f.rule
  simp only [reset,combine,List.length_cons,List.length_nil,cost]
  omega

theorem top (fs : List (Factor k l)) : (circuit fs).top ≤ 7 := by
  refine max_le (by change max 4 5 ≤ 7; decide) (Finset.sup_le fun g hg => ?_)
  have h := List.mem_toFinset.mp hg
  change g ∈ (4, Gate.fixed true) :: fs.flatMap emit at h
  rcases List.mem_cons.mp h with rfl|h
  · simp [Gate.top]
  obtain ⟨f,_,hf⟩ := List.mem_flatMap.mp h
  rw [emit,List.mem_append,List.mem_append] at hf
  rcases hf with (a|a)|a
  · simp [reset] at a
    rcases a with rfl|rfl <;> simp [Gate.top]
  · have b := writes f
    unfold Circuit.top at b
    exact ((Finset.le_sup (f:=fun v : Step k => max v.1 v.2.top)
      (List.mem_toFinset.mpr a)).trans (le_of_max_le_right b)).trans (by decide)
  simp [combine] at a
  rcases a with rfl|rfl|rfl|rfl|rfl <;> simp [Gate.top]

end Product
end AtgCheck.Feedback.Bridge
