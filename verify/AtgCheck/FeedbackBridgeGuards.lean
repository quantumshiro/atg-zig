import AtgCheck.FeedbackBridgeDictionary

/-! Each worker checks a prefix of its signed tables before scoring
its own jobs. It can accept a locally consistent partial trace even if
another worker will reject the trace. No extension oracle is needed. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open StageDescent Filter Finset StageDescent.Series
open scoped Classical Topology


namespace Product
variable {k : ℕ}

theorem suffix (w : Word k) (xs : List (Factor k 3)) (n : ℕ) :
    scores w xs = scores w (xs.take n) * scores w (xs.drop n) := by
  conv => lhs; rw [← List.take_append_drop n xs]
  simp only [scores,List.map_append,List.prod_append]

end Product

namespace Link
variable {A B F X : Type} {L : Layout F X} {s : Size} {d l v n k : ℕ}
  {c : Controller L A s} {a : Accelerator A X v} {m : Main c a B} {q : Word d}
  {t : Task B X} {u : Link c a t l n} {j : ℤ}
  {pins : View X (Word k) n l} {ops : Fin n → List (Product.Factor k 3)}

structure Guards (u : Link c a t l n) (m : Main c a B) (j : ℤ)
    (pins : View X (Word k) n l) (ops : Fin n → List (Product.Factor k 3)) where
  stop : Fin n → ℕ
  valid : ∀ x z p, u.Good j x z p → ∀ i,
    Product.scores (pins i x z) ((ops i).take (stop i)) = 1
  recover : ∀ x z, (∀ i, Product.scores (pins i x z) ((ops i).take (stop i)) ≠ 0) →
    ∃ p, u.Good j x z p
  jobs : ∀ x z p, u.Good j x z p → ∀ i,
    Product.scores (pins i x z) ((ops i).drop (stop i)) = u.packet m i x z p

namespace Guards
variable (a' : u.Guards m j pins ops)

def worker : Local (Fin n) X l where
  Choice _ := Unit
  test i x z _ := Product.scores (pins i x z) ((ops i).take (a'.stop i)) ≠ 0
  score i x z _ := Product.scores (pins i x z) (ops i)

theorem value (i : Fin n) (x : X) (z : Word l) :
    a'.worker.value i x z = (Product.scores (pins i x z) (ops i):ℝ) := by
  by_cases h : Product.scores (pins i x z) ((ops i).take (a'.stop i)) = 0
  · have v : Product.scores (pins i x z) (ops i) = 0 := by
      rw [Product.suffix _ _ (a'.stop i),h,zero_mul]
    simp [Local.value,worker,h,v]
  simp [Local.value,worker,h]
  change ((Fintype.card Unit:ℕ):ℝ) * (Product.scores (pins i x z) (ops i):ℝ) = _
  simp

def pair (x : X) (z : Word l) :
    {p // a'.worker.ok x z p} ≃ {p // u.Good j x z p} where
  toFun p := ⟨(a'.recover x z p.2).choose,(a'.recover x z p.2).choose_spec⟩
  invFun p := ⟨fun _ => (),fun i => ne_zero_of_eq_one (a'.valid x z p.val p.2 i)⟩
  left_inv _ := Subtype.ext (funext fun _ => Subsingleton.elim (α:=Unit) ..)
  right_inv p := Subtype.ext (u.unique (a'.recover x z
    (fun i => ne_zero_of_eq_one (a'.valid x z p.val p.2 i))).choose_spec p.2)

def cluster (side : Side m q) : Cluster side j (fun b x => (t.integer b x:ℝ)) l where
  wire := u.wire
  Factor := Fin n
  Job := t.Job
  owner := u.owner
  eval i b x r := t.eval i b x (t.layout u.layout r)
  contraction := t.contraction u.layout
  report := u.report side
  worker := a'.worker
  glue x z := (a'.pair x z).trans (u.exact side j x z)
  grouped x z r i := by
    let p := a'.pair x z r
    have out : side.output (((a'.pair x z).trans (u.exact side j x z) r).val.2) =
        m.pins p.val := side.emit p.val
    rw [out]
    change (Product.scores (pins i x z) (ops i):ℝ) = _
    rw [Product.suffix _ _ (a'.stop i),a'.valid _ _ _ p.property,
      a'.jobs _ _ _ p.property,one_mul,Link.packet,Task.packet,Int.cast_prod]
    exact prod_congr (by ext; simp) fun _ _ => rfl

end Guards
end Link
end AtgCheck.Feedback.Bridge
