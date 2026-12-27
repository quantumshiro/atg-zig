import AtgCheck.FeedbackBridgeBoot

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology


namespace Bridge
open StageDescent.Series

/-! Local tests are specified by the assigned rail bundles and
the visible task packets. The word supplied to the test contains
the original source. A worker never reads another worker's data. -/
variable {F : Type} {frame : Bundle F} {s : Size} {d t v D : ℕ}
  {u : Board frame s d t} {y : Display u.Input frame.Index v D}
  {p : Catalog y.Port frame.Index}

namespace Board
variable (u) (owner : frame.J → Fin t)

def reads (w : Word u.pins) : Word u.rails :=
  fun i => w (Fin.castAdd (d+u.bucket) i)

theorem projected (i : Fin t) (x : frame.Index) (q : Word d)
    (w : Word (16*s.limit)) : u.reads (u.localPins i x q w) = u.read i x := by
  ext j
  simp [reads,localPins]

def wired := ∀ i x y, u.read i x = u.read i y → ∀ j, owner j = i → x j = y j

def equalAt (i : Fin t) (x : frame.Index) :=
  ∀ j, owner j = i → ∀ a b, x j a = x j b

def check (i : Fin t) (w : Word u.pins) : ℤ :=
  if ∃ x, u.read i x = u.reads w ∧ equalAt owner i x then 1 else 0

theorem identity (h : u.wired owner) (i : Fin t) (x : frame.Index) (q : Word d)
    (w : Word (16*s.limit)) :
    (u.check owner i (u.localPins i x q w):ℝ) = equalityTest owner i x := by
  rw [check,u.projected,equalityTest]
  by_cases test : equalAt owner i x
  · rw [if_pos (show ∃ y, u.read i y = u.read i x ∧ equalAt owner i y from ⟨x,rfl,test⟩),
      Int.cast_one]
    exact (prod_eq_one fun j hj => if_pos (test _ (mem_filter.mp hj).2)).symm
  have no : ¬ ∃ y, u.read i y = u.read i x ∧ equalAt owner i y := by
    rintro ⟨y,a,b⟩
    apply test
    intro j e
    rw [← h _ _ _ a j e]
    exact b j e
  rw [if_neg no,Int.cast_zero]
  obtain ⟨j,hj⟩ := not_forall.mp test
  obtain ⟨a,b⟩ := Classical.not_imp.mp hj
  symm
  exact prod_eq_zero (mem_filter.mpr ⟨mem_univ j,a⟩) (if_neg b)

end Board

structure Placement (b : Boot p) where
  owner : frame.J → Fin t
  assigned : u.wired owner
  link : ∀ (q : Word d) (k : p.Kept s.E),
    Link ((b.draw q).book.run q) y.a (p.jobs k.val) (b.base.work k).length t
  visible : ∀ q k, (link q k).Visible (b.main q) (p.old k.val) ((b.base.work k).visible q)

namespace Placement
variable {b : Boot p} (a : Placement b)
abbrev Key (p : Catalog y.Port frame.Index) := Option (p.Kept s.E)

def charge (k : Key p) (i : Fin t) (w : Word u.pins) : ℤ := match k with
  | none => u.check a.owner i w
  | some k =>
    let q := u.source w
    (a.link q k).mark (b.main q) (p.old k.val) ((b.base.work k).visible q) i w

theorem unit (k : Key p) (i : Fin t) (w : Word u.pins) : |a.charge k i w| ≤ 1 := by
  cases k with
  | none => simp only [charge,Board.check];split <;> norm_num
  | some k => exact (a.link (u.source w) k).small ..

def cluster (q : Word d) (k : p.Kept s.E) :=
  (a.visible q k).cluster (y.side (b.draw q).book q)

theorem job (q : Word d) (k : p.Kept s.E) (i : Fin t) (x : frame.Index)
    (z : Word (b.base.work k).length) :
    (a.charge (some k) i ((b.base.work k).visible q i x z):ℝ) =
      (a.cluster q k).worker.value i x z := by
  let w := (b.base.work k).visible q i x z
  let target (q' : Word d) :=
    (a.link q' k).mark (b.main q') (p.old k.val) ((b.base.work k).visible q') i w
  have h : target (u.source w) = target q :=
    congrArg target ((b.base.work k).source q i x z)
  exact (congrArg Int.cast h).trans
    ((a.link q k).value (b.main q) (p.old k.val) ((b.base.work k).visible q) i x z).symm

end Placement

end Bridge
end AtgCheck.Feedback
