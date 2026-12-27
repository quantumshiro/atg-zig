import AtgCheck.FeedbackBridgeImage

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology


namespace Bridge
open StageDescent.Series

/-! A single processor image per public setting works for all
source words. The diagonal substitution is postponed to the
very last step. -/
variable {F : Type} {frame : Bundle F} {s : Size} {d t v D : ℕ}
  {u : Board frame s d t} {y : Display u.Input frame.Index v D}
  {p : Catalog y.Port frame.Index}

namespace Catalog
variable (p : Catalog y.Port frame.Index) {q : Word d} {e : Book u}

theorem selectors (h : p.bits+1 ≤ s.m) (k : Placement.Key p) :
    (p.plan (y.main e q)).selectors h k = p.label s.E h k := by
  cases k <;> rfl

end Catalog

namespace Placement
variable {b : Boot p} (a : Placement b)

theorem loaded {e : Image p} (h : a.Good e) (q : Word d) :
    Loaded ((b.base.install e.firmware).book.run q) (b.plan q) q u.devices := by
  refine ⟨b.base.room,?_,?_,?_⟩
  · intro z
    have same : (b.plan q).selectors b.base.room = p.label s.E b.base.room :=
      Function.Embedding.ext (p.selectors (e:=(b.draw q).book) (q:=q) _)
    rw [same]
    rfl
  · intro i eq
    change p.label s.E b.base.room i = p.label s.E b.base.room none at eq
    have hx : i = none := (p.label s.E b.base.room).injective eq
    subst i
    exact ⟨rfl,rfl,a.owner,fun j z x => a.first h q j x z⟩
  intro k i eq
  change p.label s.E b.base.room i = p.label s.E b.base.room (some k) at eq
  have hx : i = some k := (p.label s.E b.base.room).injective eq
  subst i
  exact ⟨rfl,y.side (b.draw q).book q,a.cluster q k,Equiv.refl _,
    fun z x j => a.work h q k j x z⟩

theorem executes {e : Image p} (h : a.Good e) {code : Word d}
    (enc : b.decode code = e.firmware) (q : Word d) :
    Loaded (b.system.run b.system.advice code q) (b.system.plan q) q u.devices := by
  let G (y' : Word d) :=
    Loaded ((b.draw code).book.run y') (p.plan (y.main (b.draw q).book y')) q u.devices
  change G (Copy.output (Copy.program d) q)
  rw [Copy.copies]
  have same : b.draw code = b.base.install e.firmware := congrArg b.base.install enc
  exact Eq.mpr (congrArg (fun g => Loaded (g.book.run q) (b.plan q) q u.devices) same)
    (a.loaded h q)

theorem self {e : Image p} (h : a.Good e) {code : Word d}
    (enc : b.decode code = e.firmware) :
    (b.system.controller code).Z (network u.devices) = frame.Y ℝ +
      (b.system.plan code).reduced :=
  (a.executes h enc code).exact

end Placement

end Bridge
end AtgCheck.Feedback
