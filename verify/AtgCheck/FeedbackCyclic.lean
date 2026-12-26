import AtgCheck.FeedbackBucket

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

namespace Balance

/-! Each joint group is visited in index order. Within a group the
number assigned to any two processors differs by at most one. -/

variable {I G : Type} [Fintype I] [LinearOrder I] {T : ℕ} [NeZero T]

def row (g : I → G) (k : G) := univ.filter (g · = k)

def position (g : I → G) (i : I) : Fin (row g (g i)).card :=
  ((row g (g i)).orderIsoOfFin rfl).symm ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

def cyclic (T : ℕ) [NeZero T] (g : I → G) (i : I) : Fin T :=
  ⟨(position g i).val%T,Nat.mod_lt _ (NeZero.pos _)⟩

def block (g : I → G) (k : G) (a : Fin T) := (row g k).filter (cyclic T g · = a)

lemma ordinal (g : I → G) (k : G) (x : row g k) :
    (position g x.1).val = (((row g k).orderIsoOfFin rfl).symm x).val := by
  rcases x with ⟨i,h⟩
  have e := (mem_filter.mp h).2
  subst k
  rfl

lemma top (g : I → G) (k : G) (a : Fin T) :
    (block g k a).card ≤ (row g k).card/T+1 := by
  let f (i : block g k a) : Fin ((row g k).card/T+1) :=
    ⟨(position g i.val).val/T, Nat.lt_succ_of_le (Nat.div_le_div_right (by
      have hk := (mem_filter.mp (mem_filter.mp i.2).1).2
      exact (position g i.val).isLt.le.trans_eq (by rw [hk])))⟩
  have inj : Function.Injective f := by
    rintro ⟨i,hi⟩ ⟨j,hj⟩ e
    have ai : (position g i).val%T = a.val := congrArg Fin.val (mem_filter.mp hi).2
    have aj : (position g j).val%T = a.val := congrArg Fin.val (mem_filter.mp hj).2
    have q : (position g i).val/T = (position g j).val/T := congrArg Fin.val e
    have p : (position g i).val = (position g j).val := by
      have v := Nat.div_add_mod (position g i).val T
      rw [ai,q,←aj,Nat.div_add_mod] at v
      exact v.symm
    let x : row g k := ⟨i,(mem_filter.mp hi).1⟩
    let y : row g k := ⟨j,(mem_filter.mp hj).1⟩
    have e' := (ordinal g k x).symm.trans (p.trans (ordinal g k y))
    have eq := ((row g k).orderIsoOfFin rfl).symm.injective (Fin.ext e')
    exact Subtype.ext (congrArg (fun z : row g k => z.val) eq)
  simpa using Fintype.card_le_of_injective f inj

lemma bottom (g : I → G) (k : G) (a : Fin T) :
    (row g k).card/T ≤ (block g k a).card := by
  let e := (row g k).orderIsoOfFin rfl
  let j (i : Fin ((row g k).card/T)) : Fin (row g k).card :=
    ⟨T*i.val+a.val,by
      have l := Nat.mul_le_mul_left T (show i.val+1 ≤ (row g k).card/T from i.isLt)
      rw [Nat.mul_succ] at l
      have := Nat.mul_div_le (row g k).card T
      omega⟩
  have inSet (i) : (e (j i)).val ∈ block g k a := by
    refine mem_filter.mpr ⟨(e (j i)).2,Fin.ext ?_⟩
    change (position g (e (j i)).val).val%T = a.val
    rw [ordinal g k (e (j i)), OrderIso.symm_apply_apply]
    exact (Nat.mul_add_mod ..).trans (Nat.mod_eq_of_lt a.isLt)
  let f (i) : block g k a := ⟨_,inSet i⟩
  have inj : Function.Injective f := by
    intro x y h
    have eq : e (j x) = e (j y) := Subtype.ext (congrArg (fun z : block g k a => z.val) h)
    have v : T*x.val+a.val = T*y.val+a.val := congrArg Fin.val (e.injective eq)
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (NeZero.pos T) (Nat.add_right_cancel v))
  simpa using Fintype.card_le_of_injective f inj

theorem one (g : I → G) (k : G) (a b : Fin T) :
    (block g k a).card ≤ (block g k b).card+1 :=
  (top ..).trans (Nat.succ_le_succ (bottom ..))

end Balance
end AtgCheck.Feedback
