import AtgCheck.FusionExpansion

/-! Local elimination followed by a common digit at each position.
The child tables and slices are the actual dictionary language.
Each assignment to the surviving wires is reused across all levels. -/
noncomputable section
namespace AtgCheck.Fusion
open Tasks Finset
open scoped Classical

structure Position (X : Type) where
  width : ℕ
  summed : ℕ
  children : List (Table × List Slice)
  args : X → Bits
  valid : ∀ x, (args x).length = width

namespace Position
variable {X : Type} (p : Position X)

abbrev Index := Fin (2^p.summed)
abbrev Level := Fin (p.summed+1)
def raw (x : X) (b : p.Index) := (p.children.map (factor (p.args x) b.val)).prod
def amount (x : X) := total p.summed p.children (p.args x)
def result (x : X) (l : p.Level) := (gate p.width p.summed l.val p.children).eval (p.args x)

lemma sum_raw (x : X) : ∑ b, p.raw x b = p.amount x :=
  Fin.sum_univ_eq_sum_range (fun b => (p.children.map (factor (p.args x) b)).prod) (2^p.summed)

lemma digits (x : X) :
    ∑ l : p.Level, (2:ℤ)^l.val * p.result x l = p.amount x := by
  have e := Fin.sum_univ_eq_sum_range
    (fun j => (2:ℤ)^j*(gate p.width p.summed j p.children).eval (p.args x)) (p.summed+1)
  exact e.trans (reassemble _ _ _ _)

end Position

variable {X V : Type} [Fintype X] [Fintype V] (p : V → Position X)

abbrev Private := ∀ v, (p v).Index
abbrev Levels := ∀ v, (p v).Level

def opened (q : X × Private p) := ∏ v, (p v).raw q.1 (q.2 v)
def output (l : Levels p) := ∑ x : X, ∏ v, (p v).result x (l v)
def weight (l : Levels p) := ∑ v, (l v).val

theorem integrate :
    ∑ q, opened p q = ∑ x, ∏ v, (p v).amount x := by
  simp only [opened,Fintype.sum_prod_type,← Position.sum_raw,Fintype.prod_sum]

theorem levels :
    ∑ q, opened p q = ∑ l : Levels p, (2:ℤ)^weight p l * output p l := by
  have e := Planes.expand (K:=fun v => (p v).Level) (fun _ : X => (1:ℤ))
    (fun v x => (p v).amount x) (fun _ l => (2:ℤ)^l.val)
    (fun v l x => (p v).result x l) (fun v x => (p v).digits x)
  rw [integrate]
  simpa only [one_mul,prod_pow_eq_pow_sum,output,weight] using e

end AtgCheck.Fusion
