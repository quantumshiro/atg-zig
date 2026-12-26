import AtgCheck.AppMoveSign

/-! Sum over the choices of colors in the new column that come from
its neighbor. Resolve the old multidegrees only after combining
the terms into one local map. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

variable [LinearOrder I] {i j : I}

def weight (c : K) (x y : Bit) (b : Bool) :=
  if b then (if x = 1 ∧ y = 0 then c else 0) else 1

def charge (i j : I) (c : K) (s : Sheet I n) (d : Flags n) :=
  phase K (cross (s i) (s j) + cross (move i j s d i) (move i j s d j)) *
    ∏ a, weight c (s i a) (s j a) (d a)

def channel (x : I → E) (i : I) (n : ℕ) := Layout.atom (x i) (Flags n)

lemma move_local {x : I → E} (hx : x i = x j) :
    ((slots x n).prod (channel x i n)).Local (slots x n)
      (fun z => move i j z.1 z.2) := by
  intro a s t h l e
  by_cases hi : l = i
  · subst l
    funext r
    have g : s.2 = t.2 := h.2 e
    simp [move,g,h.1 i e,h.1 j (e.trans hx)]
  by_cases hj : l = j
  · subst l
    funext r
    have g : s.2 = t.2 := h.2 (e.trans hx.symm)
    simp [move,g,h.1 i (e.trans hx.symm),h.1 j e]
  simp only [move_away _ _ hi hj]
  exact h.1 l e

lemma charge_local {x : I → E} (hx : x i = x j) (c : K) :
    ((slots x n).prod (channel x i n)).At (x i) (fun z => charge i j c z.1 z.2) := by
  intro s t h
  have g : s.2 = t.2 := h.2 rfl
  have m := move_local hx _ h
  simp only [charge]
  dsimp only at m
  rw [m i rfl,m j hx]
  simp only [h.1 i rfl,h.1 j hx,g]

variable [Fintype I] [Fintype R] [LinearOrder R] (v : Columns K I R)

lemma move_sum (h : Front i j) (c : K) (s : Sheet I n) :
    signed (determinant (mix v i j c)) s =
      ∑ d, signed (determinant v) (move i j s d) * charge i j c s d := by
  let y (a : Fin n) (b : Bool) (l : I) : Bit :=
    if b then s (Equiv.swap i j l) a else s l a
  let z (a : Fin n) (b : Bool) :=
    determinant v (y a b) * weight c (s i a) (s j a) b
  have per (a) : determinant (mix v i j c) (row s a) = ∑ b, z a b := by
    rw [transfer_minor v h,Fintype.sum_bool]
    by_cases a : s i a = 1 ∧ s j a = 0 <;>
      simp [z,weight,y,row,Function.comp_def,add_comm,mul_comm,a] <;> rfl
  rw [signed,prod_congr rfl (fun a _ => per a),Fintype.prod_sum,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [move_sign h s d,phase_add,signed,charge]
  have eq (a) : z a (d a) =
      determinant v (row (move i j s d) a) * weight c (s i a) (s j a) (d a) := rfl
  simp only [eq,prod_mul_distrib]
  ring

def send (i j : I) (c : K) (k : Degree I) (b : Bounds I n) (s : Sheet I n) :=
  ∑ d, sector (determinant v) (lift b) (move i j s d) *
    ((if degree s = k then 1 else 0) * charge i j c s d)

lemma resolve (u : Seed K I) (s : Sheet I n) :
    ∑ b : Bounds I n, sector u (lift b) s = signed u s := by
  have eq (b : Bounds I n) : degree s = lift b ↔ asBounds s = b :=
    ⟨fun h => funext fun i => Fin.ext (congrFun h i),fun h => by rw [← h]; rfl⟩
  simp [sector,eq]

lemma send_sum (h : Front i j) (c : K) (k : Degree I) :
    (∑ b : Bounds I n, send v i j c k b) = sector (determinant (mix v i j c)) k := by
  funext s
  rw [Finset.sum_apply]
  simp only [send]
  rw [sum_comm]
  simp only [← sum_mul,resolve]
  rw [sector,move_sum v h]
  split <;> simp

lemma send_res {x : I → E} (hx : x i = x j) (c : K) (k : Degree I) (b : Bounds I n) :
    (object (determinant v) x n (lift b)).Res
      (tensorObj (slots x n) (send v i j c k b)) := by
  have e := (pure_degree (K := K) x k (n := n)).pull
    (Layout.local_fst (slots x n) (channel x i n))
  exact Layout.res_pull_contract _ (move_local hx) (e.mul (charge_local hx c).pure)

lemma send_score {t : I → ℝ} (h : i ≠ j) (ht : t i = t j) (c : K) (k : Degree I)
    (b : Bounds I n) (nz : send v i j c k b ≠ 0) : score t k = score t (lift b) := by
  obtain ⟨s,e⟩ := Function.ne_iff.mp nz
  obtain ⟨d,_,g⟩ := exists_ne_zero_of_sum_ne_zero e
  have a := ((sector_ne ..).mp (left_ne_zero_of_mul g)).1
  have b : degree s = k := by
    by_contra bad
    exact g (by simp [bad])
  rw [← b,← a,move_score h ht]

end AtgCheck.Scored
