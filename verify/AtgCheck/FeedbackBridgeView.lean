import AtgCheck.FeedbackBridgeLink

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology


namespace Bridge
open StageDescent.Series

/-! A spatial condition on the wiring. If every local view extends
to a valid transmission, the transmission itself is valid. The
assigned packet must be determined by the view on valid inputs.
Neither condition refers to a machine or a weighted sum. -/
variable {A B F X W : Type} {L : Layout F X} {s : Size} {d l v n : ℕ}
  {c : Controller L A s} {a : Accelerator A X v} {m : Main c a B} {q : Word d}
  {t : Task B X} {u : Link c a t l n} {j : ℤ}

namespace Link
abbrev View (X W : Type) (n l : ℕ) := Fin n → X → Word l → W
abbrev Event (c : Controller L A s) (a : Accelerator A X v) (l : ℕ) :=
  X × Word l × Main.Pair c a

variable (u) (m : Main c a B) (j : ℤ) (f : View X W n l)
def extendsAt (i : Fin n) (w : W) (e : Event c a l) :=
  u.Good j e.1 e.2.1 e.2.2 ∧ f i e.1 e.2.1 = w

def pass (i : Fin n) (w : W) := ∃ e, u.extendsAt j f i w e

theorem local_ok {x : X} {z : Word l} {p : Main.Pair c a}
    (h : u.Good j x z p) (i : Fin n) : u.pass j f i (f i x z) :=
  ⟨(x,z,p),h,rfl⟩

structure Visible : Prop where
  global : ∀ x z, (∀ i, u.pass j f i (f i x z)) → ∃ p, u.Good j x z p
  localEq : ∀ i w e e', u.extendsAt j f i w e → u.extendsAt j f i w e' →
    u.packet m i e.1 e.2.1 e.2.2 = u.packet m i e'.1 e'.2.1 e'.2.2

def mark (i : Fin n) (w : W) :=
  if h : u.pass j f i w then
    u.packet m i h.choose.1 h.choose.2.1 h.choose.2.2 else 0

theorem small (i : Fin n) (w : W) : |u.mark m j f i w| ≤ 1 := by
  rw [mark]
  split
  · exact u.unit ..
  simp

def worker : Local (Fin n) X l where
  Choice _ := Unit
  test i x z _ := u.pass j f i (f i x z)
  score i x z _ := u.mark m j f i (f i x z)

theorem value (i : Fin n) (x : X) (z : Word l) :
    (u.worker m j f).value i x z = (u.mark m j f i (f i x z):ℝ) := by
  change (∑ _ : Unit, if u.pass j f i (f i x z) then (u.mark m j f i (f i x z):ℝ)
    else 0) = _
  by_cases h : u.pass j f i (f i x z)
  · simp [h]
  simp [h,mark]

theorem everywhere [Nonempty (Fin n)] :
    u.Visible m j (fun _ x z => (x,z)) := by
  refine ⟨?_,?_⟩
  · intro x z good
    obtain ⟨⟨y,r,p⟩,h,e⟩ := good (Classical.arbitrary _)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨p,h⟩
  rintro i w ⟨x,r,p⟩ ⟨y,z,p'⟩ ⟨h,e⟩ ⟨h',e'⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (e.trans e'.symm)
  exact congrArg (u.packet m i x r) (u.unique h h')

end Link

namespace Link.Visible
variable {f : View X W n l} (hv : u.Visible m j f)

def pair (x : X) (z : Word l) :
    {p // (u.worker m j f).ok x z p} ≃ {p // u.Good j x z p} where
  toFun p := ⟨(hv.global x z p.2).choose,(hv.global x z p.2).choose_spec⟩
  invFun p := ⟨fun _ => (),u.local_ok j f p.2⟩
  left_inv _ := Subtype.ext (funext fun _ => Subsingleton.elim (α:=Unit) ..)
  right_inv p := Subtype.ext (u.unique (hv.global x z (u.local_ok j f p.2)).choose_spec p.2)

include hv in
theorem agreed {x : X} {z : Word l} {p : Main.Pair c a} (i : Fin n)
    (h : u.Good j x z p) : u.mark m j f i (f i x z) = u.packet m i x z p := by
  rw [mark,dif_pos (u.local_ok j f h i)]
  exact hv.localEq i _ _ (x,z,p) (u.local_ok j f h i).choose_spec ⟨h,rfl⟩

def cluster (side : Side m q) : Cluster side j (fun b x => (t.integer b x:ℝ)) l where
  wire := u.wire
  Factor := Fin n
  Job := t.Job
  owner := u.owner
  eval i b x r := t.eval i b x (t.layout u.layout r)
  contraction := t.contraction u.layout
  report := u.report side
  worker := u.worker m j f
  glue x z := (hv.pair x z).trans (u.exact side j x z)
  grouped x z r i := by
    let p := hv.pair x z r
    have out : side.output (((hv.pair x z).trans (u.exact side j x z) r).val.2) =
        m.pins p.val := side.emit p.val
    rw [out]
    change (u.mark m j f i (f i x z):ℝ) = _
    rw [hv.agreed i p.property,Link.packet,Task.packet,Int.cast_prod]
    exact prod_congr (by ext; simp) fun _ _ => rfl

end Link.Visible
end Bridge
end AtgCheck.Feedback
