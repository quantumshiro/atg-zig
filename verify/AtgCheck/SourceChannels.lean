import AtgCheck.SourceLeaf

/-! Physical leg-major storage for one group of replicas. -/
noncomputable section
namespace AtgCheck.Source
open Tasks Finset
open scoped Classical

namespace Row
variable {n l : ℕ} (r : Row n l)

def packet (f : Fin n → Lanes l → Bool) := List.ofFn (fun z : Fin (n * 2^l) =>
  f (r.order (finProdFinEquiv.symm z).1) (finProdFinEquiv.symm z).2)

lemma get {m : ℕ} (g : Fin m → Bool) (i : Fin m) : (List.ofFn g).getD i.val false = g i := by
  simp [List.getD]

theorem binds (f : Fin n → Lanes l → Bool) : r.represents (r.packet f) f := by
  intro i j
  have e : i.val * 2^l + j.val = (finProdFinEquiv (i,j)).val := by
    rw [finProdFinEquiv_apply_val,Nat.mul_comm,Nat.add_comm]
  rw [e,packet,get,Equiv.symm_apply_apply]

theorem evaluate (f : Fin n → Lanes l → Bool) :
    (bottom (n*2^l) r.leaf).eval (r.packet f) =
      ∏ j : Lanes l, numeral (r.digit (r.line j.val) (r.column f j)) := by
  change ((List.range (2^l)).map (Leaf.entry r.leaf (r.packet f))).prod = _
  rw [←List.prod_toFinset _ List.nodup_range,List.toFinset_range,←Fin.prod_univ_eq_prod_range]
  exact prod_congr rfl fun j _ => r.score (r.binds f) j

end Row

open Tasks.Replicas
structure Block (V W : Type) (g l : ℕ) where
  legs : V → ℕ
  order : ∀ v, Equiv.Perm (Fin (legs v))
  wire : ∀ v, Fin (legs v) → W
  shift : ∀ v, Fin (legs v) → Whole g l
  data : ∀ v, Whole g l → (Fin (legs v) → Bool) → Digit
  uniform : V → Bool
  same : ∀ v, uniform v = true → ∀ i j, data v i = data v j

namespace Block
variable {V W : Type} {g l : ℕ} (b : Block V W g l)

def row (v : V) (h : Lanes g) : Row (b.legs v) l where
  order := b.order v
  shift i := (b.shift v i).modNat
  uniform := b.uniform v
  digit j := if u : j < 2^l then b.data v (finProdFinEquiv (h,⟨j,u⟩)) else fun _ => none

def table (v : V) (z : Whole g l) (y : Fin (b.legs v) → Bool) := numeral (b.data v z y)

def arguments (x : W → Pair g l → Bool) (v : V) (h : Lanes g)
    (i : Fin (b.legs v)) (j : Lanes l) :=
  x (b.wire v i) (Tasks.flip (b.shift v i).divNat h,j)

def score (x : W → Pair g l → Bool) (v : V) (h : Lanes g) :=
  (bottom (b.legs v * 2^l) (b.row v h).leaf).eval ((b.row v h).packet (b.arguments x v h))

theorem uniform_row (v : V) (h : Lanes g) (j : Lanes l) :
    (b.row v h).digit ((b.row v h).line j.val) = b.data v (finProdFinEquiv (h,j)) := by
  by_cases u : b.uniform v = true
  · simp only [row,Row.line,u,if_true,dif_pos (Nat.two_pow_pos l)]
    exact b.same v u _ _
  simp [row,Row.line,u,j.isLt]

theorem group (x : W → Pair g l → Bool) (v : V) (h : Lanes g) :
    b.score x v h =
      ∏ j : Lanes l, b.table v (finProdFinEquiv (h,j))
        (fun i => x (b.wire v i) (split (b.shift v i) (h,j))) := by
  rw [score,Row.evaluate]
  refine prod_congr rfl fun j _ => ?_
  rw [b.uniform_row]
  rfl

end Block
end AtgCheck.Source
