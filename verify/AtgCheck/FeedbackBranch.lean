import AtgCheck.FeedbackWorkers

noncomputable section
namespace AtgCheck.Feedback
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset
open scoped Classical Topology

/-! The branch bit precedes a fixed-length public setting. Its unused
positions in the identity branch are zeros. No old selector or device
descriptor is transmitted by this code. -/

def encode {n m : ℕ} (h : n ≤ m) : Word n ↪ Code m where
  toFun w := ⟨⟨n,by omega⟩,w⟩
  inj' _ _ e := eq_of_heq (Sigma.mk.inj e).2

variable {A X B F : Type} {L : Layout F X} {s : Size} {V : ℕ}
variable {c : Controller L A s} {a : Accelerator A X V} {m : Main c a B}

namespace Plan
variable (p : Plan m)

def header : Option p.Kept → Word (p.bits+1)
  | none => Fin.cons false (fun _ => false)
  | some v => Fin.cons true (p.code v.1)

theorem canonical : Function.Injective p.header := by
  intro x y h
  cases x <;> cases y
  · rfl
  · have := congrFun h 0
    simp [header] at this
  · have := congrFun h 0
    simp [header] at this
  next u v =>
    have g : p.code u.val = p.code v.val := by
      funext i
      simpa only [header,Fin.cons_succ] using congrFun h i.succ
    exact congrArg some (Subtype.ext (p.code.injective g))

def selectors (h : p.bits+1 ≤ s.m) : Option p.Kept ↪ Code s.m :=
  (⟨p.header,p.canonical⟩ : Option p.Kept ↪ Word (p.bits+1)).trans (encode h)

/-- Exact acceptance of the canonical encodings suffices to obtain
the reindexing of the original controller's accepted labels. -/
theorem reindex (c : Controller L A s) (h : p.bits+1 ≤ s.m)
    (accept : ∀ v, v ∈ Set.range c.code ↔ v ∈ Set.range (p.selectors h)) :
    ∃ e : Option p.Kept ≃ c.Label, ∀ v, c.code (e v) = p.selectors h v := by
  have pick (v : Option p.Kept) : ∃ i, c.code i = p.selectors h v :=
    (accept _).mpr ⟨v,rfl⟩
  choose f hf using pick
  have inj : Function.Injective f := fun i j e =>
    (p.selectors h).injective ((hf i).symm.trans ((congrArg c.code e).trans (hf j)))
  have sur : Function.Surjective f := by
    intro i
    obtain ⟨v,hv⟩ := (accept (c.code i)).mp ⟨i,rfl⟩
    exact ⟨v,c.code.injective ((hf v).trans hv)⟩
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,hf⟩

end Plan

/-- Checking each pair at its assigned factor computes the identity
on the original frame, even when a factor receives no pair. -/
theorem equality {T : Type} [Fintype T] (b : Bundle F) (owner : b.J → T) (x : b.Index) :
    (∏ t, ∏ j ∈ univ.filter (owner · = t),
      (if ∀ i k, x j i = x j k then (1:ℝ) else 0)) = b.Y ℝ x := by
  rw [prod_fiberwise univ owner (fun j => if ∀ i k, x j i = x j k then (1:ℝ) else 0),b.Y_apply]
  split
  next h => exact prod_eq_one (fun j _ => if_pos (h j))
  next h =>
    obtain ⟨j,e⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ j) (if_neg e)

end AtgCheck.Feedback
