import AtgCheck.AppExterior

/-! The crossing sign between two color blocks depends solely on
their two degree vectors. Keeping those vectors is a local projection.
The two projected sectors form a product over the original field. -/
noncomputable section
namespace AtgCheck.Scored
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open ExteriorCost (Bit Col Row Sheet hammingWeight row parity upper cross braid)
open Filter Topology Finset
open scoped Classical
variable {K E I J R X Y : Type} [Field K] {n m : ℕ}

def splice (s : Sheet I n) (t : Sheet I m) : Sheet I (n+m) :=
  fun i => Fin.append (s i) (t i)

def left (n m : ℕ) (s : Sheet I (n+m)) : Sheet I n := fun i a => s i (a.castAdd m)
def right (n m : ℕ) (s : Sheet I (n+m)) : Sheet I m := fun i a => s i (a.natAdd n)

@[simp] lemma left_splice (s : Sheet I n) (t : Sheet I m) : left n m (splice s t) = s := by
  ext; simp [left,splice]

@[simp] lemma right_splice (s : Sheet I n) (t : Sheet I m) : right n m (splice s t) = t := by
  ext; simp [right,splice]

@[simp] lemma splice_parts (s : Sheet I (n+m)) : splice (left n m s) (right n m s) = s := by
  funext i
  exact Fin.append_castAdd_natAdd

lemma degree_splice (s : Sheet I n) (t : Sheet I m) :
    degree (splice s t) = degree s + degree t := funext fun i =>
  ExteriorCost.hammingWeight_append (s i) (t i)

lemma degree_parts (s : Sheet I (n+m)) :
    degree s = degree (left n m s) + degree (right n m s) :=
  by rw [← degree_splice,splice_parts]

variable [Fintype I]

lemma pure_degree (x : I → E) (k : Degree I) :
    (slots x n).Pure (fun s => if degree s = k then (1 : K) else 0) := by
  let g (i : I) (s : Sheet I n) := if degree s i = k i then (1 : K) else 0
  have atSite (i) : (slots x n).At (x i) (g i) := by
    intro a b e
    simp only [g,degree,e i rfl]
    rfl
  refine (Layout.pure_prod (s := univ) fun i _ => (atSite i).pure).congr ?_
  intro s
  simp [g,prod_boole,funext_iff]

variable [LinearOrder I] (u : Seed K I) (x : I → E)

def crossings (k l : Degree I) : Bit :=
  upper (fun i j => (k j : Bit) * (l i : Bit))

lemma braid_splice (s : Sheet I n) (t : Sheet I m) :
    braid (splice s t) = braid s + crossings (degree s) (degree t) + braid t := by
  simp only [splice,braid,ExteriorCost.cross_append,ExteriorCost.upper_add,crossings,
    degree,ExteriorCost.cast_hammingWeight]

lemma signed_splice (s : Sheet I n) (t : Sheet I m) :
    signed u (splice s t) = signed u s * signed u t * phase K (crossings (degree s) (degree t)) := by
  have l (a : Fin n) : row (splice s t) (a.castAdd m) = row s a := by
    funext; simp [row,splice]
  have r (a : Fin m) : row (splice s t) (a.natAdd n) = row t a := by
    funext; simp [row,splice]
  simp only [signed,braid_splice,phase_add,Fin.prod_univ_add,l,r]
  ring

def split (n m : ℕ) (k l : Degree I) (s : Sheet I (n+m)) :=
  if degree (left n m s) = k ∧ degree (right n m s) = l then signed u s else 0

lemma split_splice (s : Sheet I n) (t : Sheet I m) (k l : Degree I) :
    split u n m k l (splice s t) = sector u k s * sector u l t * phase K (crossings k l) := by
  by_cases e : degree s = k
  · by_cases h : degree t = l
    · simp [split,sector,signed_splice,e,h]
    simp [split,sector,h]
  simp [split,sector,e]

lemma split_price (p : Price K E) (k l : Degree I) :
    p (tensorObj (slots x (n+m)) (split u n m k l)) =
      p (object u x n k * object u x m l) := by
  let A := slots x (n+m)
  let B := (slots x n).prod (slots x m)
  let z := phase K (crossings k l)
  let s (y : Sheet I n × Sheet I m) := splice y.1 y.2
  have f : B.Local A s := fun _ _ _ h i e => congrArg₂ Fin.append (h.1 i e) (h.2 i e)
  have g : A.Local B (fun p => (left n m p,right n m p)) := by
    intro a b c h
    exact ⟨fun i e => funext fun _ => congrFun (h i e) _,
      fun i e => funext fun _ => congrFun (h i e) _⟩
  rw [object,object,← tensorObj_prod]
  apply le_antisymm
  · apply p.res
    refine res_mask g (A.pure_const z) ?_
    intro y
    exact (congrArg _ (splice_parts y).symm).trans (split_splice u _ _ _ _)
  apply p.res
  refine res_mask f (B.pure_const z) ?_
  intro y
  simp [s,split_splice,tmul,z,mul_assoc]

lemma split_res (k l : Degree I) :
    (object u x (n+m) (k+l)).Res (tensorObj (slots x (n+m)) (split u n m k l)) := by
  let A := slots x (n+m)
  have locL : A.Local (slots x n) (left n m) :=
    fun _ _ _ h i e => funext fun _ => congrFun (h i e) _
  have locR : A.Local (slots x m) (right n m) :=
    fun _ _ _ h i e => funext fun _ => congrFun (h i e) _
  refine res_mask A.local_id (((pure_degree x k).pull locL).mul ((pure_degree x l).pull locR)) ?_
  intro s
  by_cases e : degree (left n m s) = k
  · by_cases h : degree (right n m s) = l
    · have d : degree s = k+l := by rw [degree_parts s,e,h]
      simp [split,sector,e,h,d]
    simp [split,sector,h]
  simp [split,sector,e]

lemma live_add {k l : Degree I} (hk : Live u n k) (hl : Live u m l) : Live u (n+m) (k+l) := by
  obtain ⟨s,rfl,hs⟩ := (live_iff ..).mp hk
  obtain ⟨t,rfl,ht⟩ := (live_iff ..).mp hl
  refine (live_iff ..).mpr ⟨splice s t,degree_splice _ _,(signed_ne u _).mp ?_⟩
  rw [signed_splice]
  exact mul_ne_zero (mul_ne_zero ((signed_ne ..).mpr hs) ((signed_ne ..).mpr ht)) (phase_ne _)

end AtgCheck.Scored
