import AtgCheck.FeedbackBridgeGuards

/-! Generate worker guard prefixes from the physical pin addresses of
rail copies, padding cells and the old pair verifier. Each requirement
is assigned once, even when several workers can read the same field. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset StageDescent.Series
open scoped Classical Topology


namespace Link
variable {X R : Type} {l n k : ℕ} {pins : View X (Word k) n l}
abbrev Op (k : ℕ) := Product.Factor k 3

def test (f : Op k) (w : Word k) := f.rule (w ∘ f.pins)

structure Readable (pins : View X (Word k) n l) (p : X → Word l → Prop) where
  worker : Fin n
  check : Op k
  eval : ∀ x z, test check (pins worker x z) = if p x z then 1 else 0

namespace Readable

def copy {a b : X → Word l → Bool} (i : Fin n) (j h : Fin k)
    (left : ∀ x z, pins i x z j = a x z) (right : ∀ x z, pins i x z h = b x z) :
    Readable pins (fun x z => a x z = b x z) where
  worker := i
  check := ⟨![j,h,h],fun v => if v 0 = v 1 then 1 else 0,fun v => by split <;> norm_num⟩
  eval x z := by simp [test,left,right]

def zero {a : X → Word l → Bool} (i : Fin n) (j : Fin k)
    (read : ∀ x z, pins i x z j = a x z) :
    Readable pins (fun x z => a x z = false) where
  worker := i
  check := ⟨fun _ => j,fun v => if v 0 = false then 1 else 0,fun v => by split <;> norm_num⟩
  eval x z := by simp [test,read]

variable [Fintype R] {p : R → X → Word l → Prop} (a : ∀ r, Readable pins (p r))

def owned (i : Fin n) := univ.filter fun r => (a r).worker = i
def checks (i : Fin n) := (owned a i).toList.map fun r => (a r).check

theorem count : ∑ i, (checks a i).length = Fintype.card R := by
  simp only [checks,List.length_map,length_toList,owned]
  simpa using sum_fiberwise univ (fun r => (a r).worker) (fun _ => (1:ℕ))

theorem accepts (i : Fin n) (x : X) (z : Word l) :
    Product.scores (pins i x z) (checks a i) =
      if ∀ r, (a r).worker = i → p r x z then 1 else 0 := by
  rw [Product.scores,checks,List.map_map,prod_map_toList]
  change (∏ r ∈ owned a i, test (a r).check (pins i x z)) = _
  split
  next h =>
    refine prod_eq_one fun r hr => ?_
    have e := (mem_filter.mp hr).2
    rw [←e,(a r).eval,if_pos (h _ e)]
  next h =>
    push Not at h
    obtain ⟨r,e,no⟩ := h
    exact prod_eq_zero (mem_filter.mpr ⟨mem_univ r,e⟩)
      (by rw [←e,(a r).eval,if_neg no])

end Readable

variable {A B F : Type} {L : Layout F X} {s : Size} {v : ℕ}
  {c : Controller L A s} {a : Accelerator A X v} {m : Main c a B}
  {t : Task B X} {u : Link c a t l n} {j : ℤ}

abbrev Padding (u : Link c a t l n) := {i // i ∉ Set.range u.wire.pack.atBit}

structure Fields (u : Link c a t l n) (j : ℤ) (pins : View X (Word k) n l) (R : Type) where
  rule : R → (u.wire.Checked → Bool) → Prop
  report : ∀ w, (∀ r, rule r w) ↔ ∃ p, Main.exponent c a p = j ∧ w = u.send p
  verify : ∀ r, Readable pins (fun _ z => rule r (u.wire.reports z))
  move : ∀ i, Readable pins (fun x z => z (u.wire.pack.atBit (.inr i)) = u.wire.pack.read x i)
  pad : ∀ i : Padding u, Readable pins (fun _ z => z i.val = false)

namespace Fields
variable (h : u.Fields j pins R)
abbrev Index (u : Link c a t l n) (R : Type) := u.wire.pack.Moved ⊕ Padding u ⊕ R

def obligation : Index u R → X → Word l → Prop
  | .inl i => fun x z => z (u.wire.pack.atBit (.inr i)) = u.wire.pack.read x i
  | .inr (.inl i) => fun _ z => z i.val = false
  | .inr (.inr r) => fun _ z => h.rule r (u.wire.reports z)

def route : ∀ i, Readable pins (h.obligation i)
  | .inl i => h.move i
  | .inr (.inl i) => h.pad i
  | .inr (.inr r) => h.verify r

theorem exact (x : X) (z : Word l) :
    (∀ i, h.obligation i x z) ↔ ∃ p, u.Good j x z p := by
  constructor
  · intro ok
    obtain ⟨p,exp,eq⟩ := (h.report (u.wire.reports z)).mp fun r => ok (.inr (.inr r))
    exact ⟨p,exp,⟨fun i => ok (.inl i),fun i hi => ok (.inr (.inl ⟨i,hi⟩))⟩,eq⟩
  rintro ⟨p,exp,⟨moved,pad⟩,eq⟩ (i|i|r)
  · exact moved i
  · exact pad i.val i.property
  · exact (h.report _).mpr ⟨p,exp,eq⟩ r

variable [Fintype R] (jobs : Fin n → List (Op k))
def schedule (i : Fin n) := Readable.checks h.route i ++ jobs i

theorem count : ∑ i, (h.schedule jobs i).length =
    Fintype.card u.wire.pack.Moved + (Fintype.card (Padding u) + Fintype.card R) +
      ∑ i, (jobs i).length := by
  simp only [schedule,List.length_append,sum_add_distrib,Readable.count,Index,Fintype.card_sum]

def guards (localJobs : ∀ x z p, u.Good j x z p → ∀ i,
    Product.scores (pins i x z) (jobs i) = u.packet m i x z p) :
    u.Guards m j pins (h.schedule jobs) where
  stop i := (Readable.checks h.route i).length
  valid x z p good i := by
    rw [schedule,List.take_left,Readable.accepts]
    exact if_pos fun r _ => (h.exact x z).mpr ⟨p,good⟩ r
  recover x z passes := by
    apply (h.exact _ _).mp
    intro r
    have pos := passes (h.route r).worker
    rw [schedule,List.take_left,Readable.accepts] at pos
    by_contra bad
    exact pos (if_neg fun ok => bad (ok r rfl))
  jobs x z p good i := by
    rw [schedule,List.drop_left]
    exact localJobs x z p good i

end Fields


end Link

namespace Link
namespace Distribute
variable {I : Type} [Fintype I] {n k : ℕ} (owner : I → Fin n) (gates : I → List (Op k))

def worker (i : Fin n) :=
  (univ.filter (owner · = i)).toList.flatMap gates

omit [Fintype I] in
theorem flat (ids : List I) (x : Word k) :
    Product.scores x (ids.flatMap gates) = (ids.map (fun r => Product.scores x (gates r))).prod := by
  induction ids with
  | nil => simp [Product.scores]
  | cons r ids ih =>
    rw [List.flatMap_cons,List.map_cons,List.prod_cons,←ih]
    simp only [Product.scores,List.map_append,List.prod_append]

theorem apply (i : Fin n) (x : Word k) :
    Product.scores x (worker owner gates i) =
      ∏ r ∈ univ.filter (owner · = i), Product.scores x (gates r) := by
  rw [worker,flat,prod_map_toList]

theorem count :
    ∑ i, (worker owner gates i).length = ∑ r, (gates r).length := by
  simp only [worker,List.length_flatMap,sum_map_toList]
  exact sum_fiberwise univ owner (fun r => (gates r).length)

end Distribute

namespace Fields
variable {X A B F R : Type} {L : Layout F X} {s : Size} {v l n k : ℕ}
  {c : Controller L A s} {a : Accelerator A X v} {m : Main c a B}
  {t : Task B X} {u : Link c a t l n} {j : ℤ}
  {pins : View X (Word k) n l} [Fintype R]
  (h : u.Fields j pins R) (gates : t.Job → List (Op k))

def compile (atJob : ∀ x z p, u.Good j x z p → ∀ r,
    Product.scores (pins (u.owner r) x z) (gates r) =
      t.eval r (m.pins p) x (t.layout u.layout (u.wire.data z))) :
    u.Guards m j pins (h.schedule (Distribute.worker u.owner gates)) := by
  apply h.guards
  intro x z p good i
  rw [Distribute.apply,packet,Task.packet]
  refine prod_congr rfl fun r hr => ?_
  have e := (mem_filter.mp hr).2
  rw [←e,atJob _ _ _ good]

theorem size :
    ∑ i, (h.schedule (Distribute.worker u.owner gates) i).length =
    Fintype.card u.wire.pack.Moved + (Fintype.card (Padding u) + Fintype.card R) +
      ∑ r, (gates r).length := by
  rw [count,Distribute.count]

end Fields

namespace Identity
variable {F : Type} {b : Bundle F} {k n : ℕ}

structure Rails (b : Bundle F) (k n : ℕ) where
  owner : b.J → Fin n
  bits : b.J → ℕ
  letter : ∀ j, b.A j ↪ Word (bits j)
  pin : ∀ j, b.P j → Fin (bits j) → Fin k
  first : ∀ j, b.P j

namespace Rails
variable (r : Rails b k n)

def eqGate (a b : Fin k) : Op k :=
  ⟨![a,b,b],fun v => if v 0 = v 1 then 1 else 0,fun v => by split <;> norm_num⟩

def labels (j : b.J) := (univ : Finset (b.P j × Fin (r.bits j))).toList.map
  fun p => eqGate (r.pin j p.1 p.2) (r.pin j (r.first j) p.2)

def schedule := Distribute.worker r.owner r.labels

theorem size : ∑ i, (r.schedule i).length = ∑ j, Fintype.card (b.P j) * r.bits j := by
  rw [schedule,Distribute.count]
  simp [labels]

theorem label (j : b.J) (w : Word k) (x : b.Index)
    (read : ∀ p i, w (r.pin j p i) = r.letter j (x j p) i) :
    Product.scores w (r.labels j) = if ∀ p q, x j p = x j q then 1 else 0 := by
  rw [Product.scores,labels,List.map_map,prod_map_toList]
  simp only [Function.comp_apply,eqGate,Matrix.cons_val_zero,Matrix.cons_val_one,read]
  split
  next hx => exact prod_eq_one fun _ _ => if_pos (by rw [hx _ (r.first j)])
  next hx =>
    have diff : ∃ p, x j p ≠ x j (r.first j) := by
      by_contra! h
      exact hx (fun p q => (h p).trans (h q).symm)
    obtain ⟨p,hp⟩ := diff
    have ne : r.letter j (x j p) ≠ r.letter j (x j (r.first j)) := (r.letter j).injective.ne hp
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    exact prod_eq_zero (mem_univ (p,i)) (if_neg hi)

theorem compare (i : Fin n) (w : Word k) (x : b.Index)
    (read : ∀ j, r.owner j = i → ∀ p t, w (r.pin j p t) = r.letter j (x j p) t) :
    (Product.scores w (r.schedule i):ℝ) = equalityTest r.owner i x := by
  rw [schedule,Distribute.apply,Int.cast_prod,equalityTest]
  refine prod_congr rfl fun j h => ?_
  rw [r.label j w x (read j (mem_filter.mp h).2)]
  split <;> simp

end Rails
end Identity

end Link

end AtgCheck.Feedback.Bridge
