import AtgCheck.AppDirect

/-! The finite optimum and its limit both add on independent summands. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J] [Fintype R] [LinearOrder R]
  (v : J → Columns K I R) (p : Price K E) (b : J → I → Pos E)

lemma direct_price (x : J → I → E) (k : J → Degree I) :
    p (object (determinant (block v)) (collect x) n (collect k)) =
      p (∏ j, object (determinant (v j)) (x j) n (k j)) := by
  let L j := slots (x j) n
  let M := slots (collect x) n
  let u (j : J) := (sector (determinant (v j)) (k j) : Sheet I n → K)
  let z := phase K (balance J R n)
  have g : M.Local (Layout.pi L) group := fun _ _ _ h j i e => h (toLex (j,i)) e
  have f : (Layout.pi L).Local M collect := fun _ _ _ h q e => h (ofLex q).1 (ofLex q).2 e
  change _ = p (∏ j, tensorObj (L j) (u j))
  rw [← tensorObj_pi L u]
  apply le_antisymm
  · apply p.res
    refine res_mask g (M.pure_const z) ?_
    intro s
    exact direct_sector v k (group s)
  apply p.res
  refine res_mask f ((Layout.pi L).pure_const z) ?_
  intro s
  rw [direct_sector]
  simp [z,tpi,u,mul_assoc]

def award (v : Columns K I R) (p : Price K E) (b : I → Pos E) :=
  value (determinant v) p (fun i => (b i).1) (fun i => (b i).2)

lemma direct_award {k : J → Degree I} (h : ∀ j, Live (determinant (v j)) n (k j)) :
    award (block v) p (collect b) n (collect k) =
      ∑ j, award (v j) p (b j) n (k j) := by
  let x j i := (b j i).1
  let t j i := (b j i).2
  change value _ p (collect x) (collect t) n _ = _
  rw [value,direct_price,p.prod _ _ (fun j _ => (live_object ..).mpr (h j))]
  simp only [award,value,sum_add_distrib,← mul_sum]
  exact congrArg (_ + ·) (sum_lex _)

lemma amount_direct (h : ∀ j, spans (v j)) (n : ℕ) :
    amount (block v) p (collect b) n = ∑ j, amount (v j) p (b j) n := by
  apply le_antisymm
  · obtain ⟨k,hk,eq⟩ := best _ p (fun l => (collect b l).1)
      (fun l => (collect b l).2) ((spanning _).mpr (block_spans v h)) n
    have e := (direct_live (n := n) v (group k)).mp hk
    refine (eq.trans (direct_award v p b e)).le.trans ?_
    exact sum_le_sum fun j _ => le_maximum _ _ _ _ (e j)
  choose k hk eq using fun j => best _ p (fun i => (b j i).1)
    (fun i => (b j i).2) ((spanning _).mpr (h j)) n
  have g : (∑ j, amount (v j) p (b j) n) = ∑ j, award (v j) p (b j) n (k j) :=
    sum_congr rfl fun j _ => eq j
  rw [g,← direct_award v p b hk]
  exact le_maximum _ _ _ _ ((direct_live v k).mpr hk)

theorem direct_sum (h : ∀ j, spans (v j)) :
    Φ (block v) p (collect b) = ∑ j, Φ (v j) p (b j) := by
  apply tendsto_nhds_unique (amount_limit _ p (collect b) (block_spans v h))
  simp only [amount_direct v p b h,sum_div]
  exact tendsto_finsetSum _ fun j _ => amount_limit _ p (b j) (h j)

end AtgCheck.Scored
