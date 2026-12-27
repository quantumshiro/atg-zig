import AtgCheck.PlatformRecipe

/-! Compile a retained table before reading the source or loading the
firmware. The blank script fixes the labels, shifts and port addresses. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Dispatch.Loopback.Plan
open OAI.NumberTheory.Transcendence Tensor TensorRate TensorRate.Copy
open StageDescent StageDescent.Series Budget Finset
open scoped Classical

variable {b : Budget} {D A : ℕ → ℕ} {n : ℕ} {F : Type} {frame : Bundle F}
  {u : Board frame (b.controller n) ((h n)^2) (T n)}
  (p : Plan b A n) {y : Display u.Input frame.Index (V n) (D n)}
  (s : Recipe (D:=D) p y)

def stub : Script s.catalog where
  room := (Nat.add_le_add_right s.capacity.header _).trans p.win.branch
  identity := blank u
  work _ := output u p.assignment p.win.alignment (Equiv.refl _) (fun _ _ _ h => h)

variable (k : s.catalog.Kept (b.E n))

def cluster : Panel ((stub p s).checker (fun _ => false) (s.catalog.old k.val))
    (s.catalog.jobs k.val) p.assignment p.win.alignment :=
  (panel _ _ _ _ (by
    rw [p.size]
    apply Nat.mul_le_mul_left
    exact s.room k)).some

def owner (_ : (s.catalog.jobs k.val).Job) := (p.cluster s k).owner

def work := Link.Distribute.worker (p.owner s k) (s.gates k)

def code : Fin (T n) → List (Link.Op u.pins) :=
  ((p.cluster s k).fields (p.owner s k) (Equiv.refl _) (fun _ _ _ h => h)
    (fun _ => false)).schedule (p.work s k)

theorem pay (i : Fin (T n)) : 412*((p.code s k) i).length ≤ cost n (Socket.span b A n) := by
  have few : ∑ j, (p.work s k j).length ≤ s.catalog.ranks y.a+1 := by
    rw [work,Link.Distribute.count]
    exact s.count k
  have total := Panel.total (p.cluster s k) (p.owner s k) (Equiv.refl _)
    (fun _ _ _ h => h) (p.work s k) (fun _ => false)
  change (∑ j, ((p.code s k) j).length) + _ + s.catalog.ranks y.a =
    p.assignment.length + 1 + _ at total
  have le := single_le_sum (f:=fun i => ((p.code s k) i).length)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [p.size] at total
  unfold cost
  omega

def loadFor : Load u := p.load u (p.code s k) (p.pay s k)

def choice : (p.loadFor s k).Choice := ⟨p.assignment,fits p.win p.caps _ p.own⟩

theorem program : (p.loadFor s k).ops (p.choice s k).val = p.code s k := by
  change (if p.assignment.owner = Prod.fst then p.code s k else fun _ => []) = _
  rw [if_pos p.own]

end AtgCheck.Feedback.Bridge.Dispatch.Loopback.Plan
