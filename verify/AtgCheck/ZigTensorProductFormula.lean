import AtgCheck.ZigTensorSplitRules
import AtgCheck.ZigTensorFinite

/-! Closed form of a sitewise tensor product. Local pair (x,y)
has index x*b+y where b is the dimension of the second leg. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {Γ : Env} {a b c r : Kind} {f : Links K} {s : Stack K Γ}
namespace Ten
variable {d e out : Tensor}
variable {ds cs es : List ℕ} {x y : K} {g : Heap K}
variable {rep : K → R → Prop} {X Y Z : ℕ → R} {allow : Stop → Prop} {P : Heap K → Tensor → Prop}
open Split
variable {u t z : List Site} {digit : Site} {ptr : Address}

def paired (ds es : List ℕ) := List.zipWith (· * ·) ds es

theorem paired_len (same : ds.length = es.length) : (paired ds es).length = ds.length := by
  simp [paired,same]

theorem paired_prod (same : ds.length = es.length) :
    (paired ds es).prod = ds.prod*es.prod := by
  induction ds generalizing es with
  | nil =>
    cases es with
    | nil => rfl
    | cons => simp at same
  | cons d ds ih =>
    cases es with
    | nil => simp at same
    | cons e es =>
      change d*e*(paired ds es).prod = (d*ds.prod)*(e*es.prod)
      rw [ih (Nat.succ.inj same)]
      ac_rfl

theorem paired_shape (hd : Shape p ds) (he : Shape p es)
    (same : ds.length = es.length) (size : Fits p (ds.prod*es.prod)) :
    Shape p (paired ds es) := by
  rw [← paired_prod same] at size
  exact ⟨(paired_len same).symm ▸ hd.length,size,by
    rw [paired_prod same]; exact Nat.mul_pos hd.positive he.positive⟩

theorem paired_sites (same : ds.length = es.length) (hi : i < (paired ds es).prod) :
    ∃ z : List Site, left z = ds ∧ right z = es ∧ input z = i := by
  obtain ⟨hc,ha⟩ := Coord.unpack_valid hi
  obtain ⟨z,hx,hy,hc'⟩ := Split.of_digits same hc
  refine ⟨z,hx,hy,?_⟩
  rw [input,pair,hx,hy,hc']
  exact ha

def selectX (ds es : List ℕ) (i : ℕ) :=
  position ds (List.zipWith (· / ·) (Coord.unpack (paired ds es) i) es)

def selectY (ds es : List ℕ) (i : ℕ) :=
  position es (List.zipWith (· % ·) (Coord.unpack (paired ds es) i) es)

theorem unpacked (z : List Site) : Coord.unpack (dims z) (input z) = digits z := by
  obtain ⟨a,h⟩ := Coord.unpack_valid (valid z).bound
  exact a.unique (valid z) h

theorem pair_dims (z : List Site) : paired (left z) (right z) = dims z := (pair z).symm

theorem selectX_input (z : List Site) : selectX (left z) (right z) (input z) = row z := by
  rw [selectX,pair_dims,unpacked,project_left]
  rfl

theorem selectY_input (z : List Site) : selectY (left z) (right z) (input z) = col z := by
  rw [selectY,pair_dims,unpacked,project_right]
  rfl

def multiplied [Mul R] (ds es : List ℕ) (X Y : ℕ → R) (i : ℕ) :=
  X (selectX ds es i) * Y (selectY ds es i)

theorem multiplied_input [Mul R] (z : List Site) (X Y : ℕ → R) :
    multiplied (left z) (right z) X Y (input z) = X (row z) * Y (col z) := by
  rw [multiplied,selectX_input,selectY_input]

end Ten
end AtgCheck.Zig.Dense
