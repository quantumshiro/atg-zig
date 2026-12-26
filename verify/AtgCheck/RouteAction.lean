import AtgCheck.RoutePorts

/-! A local matrix must preserve every absent coordinate. On that
diagonal its entries may only depend on the coordinates at the step.
These two ordinary matrix conditions imply a pure tensor. -/
noncomputable section
namespace AtgCheck.Route
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Topology Real
open Filter Finset
variable {X I J : Type} {x y z a b c d δ η ε s n τ : ℝ}
open AtgCheck.Laurent
open scoped Matrix
variable {M N Y R : Type} {w t : ℝ}

namespace Ports
variable (D : Ports I M) {p q r : I → Plane} {z : Plane} {A : Matrix M M ℂ}

def outside (p : I → Plane) (z : Plane) (x y : M) :=
  ∀ i, p i ≠ z → D.coords x i = D.coords y i

structure Acts (p : I → Plane) (z : Plane) (A : Matrix M M ℂ) : Prop where
  diagonal : ∀ i j, ¬D.outside p z i j → A i j = 0
  reads : ∀ i j a b, (D.layout p).rel z i a → (D.layout p).rel z j b →
    D.outside p z i j → D.outside p z a b → A i j = A a b

variable [Fintype I]
variable {D}

lemma Acts.pure (h : D.Acts p z A) :
    ((D.layout p).prod (D.layout p)).Pure (kernel A) := by
  let L := (D.layout p).prod (D.layout p)
  let upd (x : M × M) := D.coords.symm fun i =>
    if p i = z then D.coords x.2 i else D.coords x.1 i
  have fixed (x : M × M) : D.outside p z x.1 (upd x) := by
    intro i hi
    simp [upd,hi]
  let g (x : M × M) := A x.1 (upd x)
  have point : L.At z g := by
    intro x y xy
    apply h.reads _ _ _ _ xy.1 _ (fixed x) (fixed y)
    intro i hi
    simp [upd,hi,xy.2 i hi]
  let keep (i : I) (x : M × M) : ℂ := if D.coords x.1 i = D.coords x.2 i then 1 else 0
  have per (i) : L.At (p i) (keep i) := by
    intro x y xy
    simp only [keep,xy.1 i rfl,xy.2 i rfl]
  let s := univ.filter (fun i => p i ≠ z)
  have sep := Layout.pure_prod (s:=s) (T:=keep) (fun i _ => (per i).pure)
  apply (point.pure.mul sep).congr
  intro x
  have e : (∏ i ∈ s, keep i x) = if D.outside p z x.1 x.2 then 1 else 0 := by
    simp [keep,s,Finset.prod_boole,outside]
    congr 1
  simp only [e,kernel,g]
  split
  next eq =>
    have a : upd x = x.2 := by
      apply D.coords.injective
      ext i
      by_cases hi : p i = z
      · simp [upd,hi]
      simp [upd,hi,eq i hi]
    rw [a,mul_one]
  next neq => rw [h.diagonal _ _ neq,mul_zero]

variable [Fintype M] [Nonempty M]

/-- A step has no extra price when the necessary factors are present. -/
theorem local_cost (h : D.Acts q z A) :
    Cost (D.layout r) (D.layout p) A (D.charge p q + D.charge q r) := by
  have k := (D.wires q r).mul ((free h.pure).mul (D.wires p q))
  rw [Matrix.one_mul,Matrix.mul_one,zero_add,add_comm] at k
  exact k

omit [Fintype I] [Nonempty M] in
/-- At the output point the auxiliary projector is free. -/
theorem project [Fintype X] {L : Layout Plane X} {t : Matrix M X ℂ}
    (ht : Cost (D.layout p) L t w) (seen : X → M → Bool)
    (depends : ∀ x y i j, L.rel z x y → (D.layout p).rel z i j → seen x i = seen y j) :
    Cost (D.layout p) L (Matrix.of fun i x => if seen x i then t i x else 0) w := by
  let g (x : M × X) : ℂ := if seen x.2 x.1 then 1 else 0
  have h : ((D.layout p).prod L).At z g := by
    intro x y xy
    simp only [g,depends _ _ _ _ xy.2 xy.1]
  have a := ht.mask g h.pure
  have b : (Matrix.of fun i x => t i x * g (i,x)) =
      (Matrix.of fun i x => if seen x i then t i x else 0) := by
    ext i x
    simp [g]
  exact b ▸ a

end Ports
end AtgCheck.Route
