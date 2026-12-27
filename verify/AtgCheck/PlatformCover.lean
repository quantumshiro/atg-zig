import AtgCheck.PlatformReadout

/-! Split a local Boolean task into mutually exclusive settings.
Each setting tests one prefix and evaluates one final ternary table.
The same list of tables works over the entire event type. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.BitTask.Cover
open OAI.NumberTheory.Transcendence Tensor
open Finset
open scoped Classical

variable {I : Type} {k d : ℕ} (pins : I → Word k) (ok : I → Prop)
    (head : Fin d → Fin k) (tail : Fin 3 → Fin k)

def Visible := ∀ i j, pins i ∘ head = pins j ∘ head → pins i ∘ tail = pins j ∘ tail →
    (ok i ↔ ok j)

theorem complete (f : Word (d+3) → Prop) :
    Visible id f (Fin.castAdd 3) (Fin.natAdd d) := by
  intro i j h t
  have e : i = j := by
    funext r
    refine Fin.addCases (fun x => ?_) (fun x => ?_) r
    · exact congrFun h x
    · exact congrFun t x
  rw [e]

def pin (j : Fin k) (v : Bool) : Link.Op k where
  pins _ := j
  rule x := if x 0 = v then 1 else 0
  bounded _ := by split <;> norm_num

def heads (w : Word d) := univ.toList.map (fun j => pin (head j) (w j))

def program (w : Word d) := heads head w ++
  [gate pins (fun i => pins i ∘ head = w ∧ ok i) tail]

def active := univ.filter fun w : Word d => ∃ i, pins i ∘ head = w ∧ ok i

theorem count : (active pins ok head).card ≤ 2^d :=
  (card_le_univ _).trans_eq (words d)

theorem size (w : Word d) : (program pins ok head tail w).length = d+1 := by
  simp [program,heads]

theorem first (w : Word d) (x : Word k) :
    Product.scores x (heads head w) = if x ∘ head = w then 1 else 0 := by
  rw [Product.scores,heads,List.map_map,prod_map_toList]
  split
  next e =>
    apply prod_eq_one
    intro i _
    simp [pin,←congrFun e i]
  next e =>
    obtain ⟨i,ne⟩ := Function.ne_iff.mp e
    apply prod_eq_zero (mem_univ i)
    simpa [pin] using ne

theorem score (locality : Visible pins ok head tail) (w : Word d) (i : I) :
    Product.scores (pins i) (program pins ok head tail w) =
      if pins i ∘ head = w ∧ ok i then 1 else 0 := by
  have e : Product.scores (pins i) (program pins ok head tail w) =
      Product.scores (pins i) (heads head w) *
        Link.test (gate pins (fun x => pins x ∘ head = w ∧ ok x) tail) (pins i) := by
    simp [Product.scores,program,Link.test]
  rw [e,first]
  by_cases hw : pins i ∘ head = w
  · have eq : (∃ x, pins x ∘ tail = pins i ∘ tail ∧ pins x ∘ head = w ∧ ok x) ↔ ok i := by
      exact ⟨fun ⟨x,v,u,h⟩ => (locality x i (u.trans hw.symm) v).mp h,
        fun hi => ⟨i,rfl,hw,hi⟩⟩
    simp [Link.test,gate,eq,hw]
  · simp [hw]

theorem disjoint (locality : Visible pins ok head tail) (i : I) {x y : Word d}
    (a : Product.scores (pins i) (program pins ok head tail x) ≠ 0)
    (b : Product.scores (pins i) (program pins ok head tail y) ≠ 0) : x = y := by
  rw [score _ _ _ _ locality] at a b
  split_ifs at a b with h g <;> first | contradiction | exact h.1.symm.trans g.1

theorem exact (locality : Visible pins ok head tail) (i : I) :
    ∑ w ∈ active pins ok head, Product.scores (pins i) (program pins ok head tail w) =
      if ok i then 1 else 0 := by
  simp_rw [score _ _ _ _ locality]
  by_cases hi : ok i
  · have mem : pins i ∘ head ∈ active pins ok head :=
      mem_filter.mpr ⟨mem_univ _,i,rfl,hi⟩
    simp [hi,mem]
  · simp [hi]

theorem absolute (locality : Visible pins ok head tail) (i : I) :
    ∑ w ∈ active pins ok head, |Product.scores (pins i) (program pins ok head tail w)| ≤ 1 := by
  have pos (w) : 0 ≤ Product.scores (pins i) (program pins ok head tail w) := by
    rw [score _ _ _ _ locality]; split <;> norm_num
  simp_rw [abs_of_nonneg (pos _)]
  rw [exact _ _ _ _ locality]
  split <;> norm_num

end AtgCheck.Feedback.Bridge.BitTask.Cover
