import AtgCheck.FeedbackBridgeGuards

/-! Compile a controller from routed tests and score tables, using
only the local checks evaluated on reachable messages. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset StageDescent.Series
open scoped Classical Topology


variable {F : Type} {frame : Bundle F} {s : Size} {d t v D : ℕ}
  {u : Board frame s d t} {y : Display u.Input frame.Index v D}
  {p : Catalog y.Port frame.Index}


namespace Processor
variable (a : Processor p) {script : Script p}

def binary := Dictionary.program a.bits

theorem evaluated (k : Placement.Key p) (i : Fin t) (x : Word u.pins) :
    u.amount ((a.image a.binary).firmware k i) x = Product.scores x (a.schedule k i) := by
  rw [Image.compiled]
  have eq : Dictionary.load (k:=u.pins) a.bits a.binary = id :=
    funext (Dictionary.loaded a.bits)
  change (a.gates _ k i).answer x = _
  rw [gates,eq,List.map_id,Product.exact]

structure Routed (script : Script p) where
  owner : frame.J → Fin t
  compare : ∀ i q x (z : Word 0),
    (Product.scores (script.first.visible q i x z) (a.schedule none i):ℝ) =
      equalityTest owner i x
  link : ∀ (q : Word d) (k : p.Kept s.E),
    Link (((a.boot script).draw q).book.run q) y.a (p.jobs k.val) (script.work k).length t
  guards : ∀ q k, (link q k).Guards ((a.boot script).main q) (p.old k.val)
    ((script.work k).visible q) (a.schedule (some k))

namespace Routed
variable {a} (r : a.Routed script)

def cluster (q : Word d) (k : p.Kept s.E) :=
  (r.guards q k).cluster (y.side ((a.boot script).draw q).book q)

include r in
theorem loaded (q : Word d) :
    Loaded ((script.install (a.image a.binary).firmware).book.run q)
      ((a.boot script).plan q) q u.devices := by
  refine ⟨script.room,?_,?_,?_⟩
  · intro z
    have same : ((a.boot script).plan q).selectors script.room = p.label s.E script.room :=
      Function.Embedding.ext (p.selectors (e:=((a.boot script).draw q).book) (q:=q) _)
    rw [same]
    rfl
  · intro i eq
    change p.label s.E script.room i = p.label s.E script.room none at eq
    have hx : i = none := (p.label s.E script.room).injective eq
    subst i
    refine ⟨rfl,rfl,r.owner,fun j z x => ?_⟩
    exact (congrArg (Int.cast (R:=ℝ)) (a.evaluated none j
      (script.first.visible q j x z))).trans (r.compare j q x z)
  intro k i eq
  change p.label s.E script.room i = p.label s.E script.room (some k) at eq
  have hx : i = some k := (p.label s.E script.room).injective eq
  subst i
  refine ⟨rfl,y.side ((a.boot script).draw q).book q,r.cluster q k,Equiv.refl _,
    fun z x j => ?_⟩
  exact (congrArg (Int.cast (R:=ℝ)) (a.evaluated (some k) j
    ((script.work k).visible q j x z))).trans ((r.guards q k).value j x z).symm

include r in
theorem universal (q : Word d) :
    Loaded ((a.boot script).system.run (a.boot script).system.advice a.binary q)
      ((a.boot script).system.plan q) q u.devices := by
  let b := a.boot script
  let G (y' : Word d) :=
    Loaded ((b.draw a.binary).book.run y') (p.plan (y.main (b.draw q).book y')) q u.devices
  change G (Copy.output (Copy.program d) q)
  rw [Copy.copies]
  exact r.loaded q

include r in
theorem self : ((a.boot script).system.controller a.binary).Z (network u.devices) =
    frame.Y ℝ + ((a.boot script).system.plan a.binary).reduced :=
  (r.universal a.binary).exact

end Routed
end Processor
end AtgCheck.Feedback.Bridge
