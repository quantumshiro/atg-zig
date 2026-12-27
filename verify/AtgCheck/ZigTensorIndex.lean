import AtgCheck.ZigTensorCoordinates
import AtgCheck.ZigDecode
import OAI.NumberTheory.Transcendence.Tensor.Layout

/-! The physical mixed-radix index is equivalent to the dependent
coordinate product in the OpenAI tensor layout. The empty product
is a singleton. No positivity assumption is needed to construct
the equivalence. -/
namespace AtgCheck.Zig.Dense
variable {K L A B R : Type} {p fuel owner len i j n m : ℕ} {h h' : Heap K} {v w : Span}
variable {ds cs es : List ℕ}

theorem digit_at (a : Digits ds cs) (i : ℕ) (hi : i < ds.length) :
    cs[i]'(hi.trans_eq a.lengths) < ds[i] := by
  induction a generalizing i with
  | nil => simp at hi
  | cons h _ ih =>
    cases i with
    | zero => exact h
    | succ j => exact ih j (Nat.lt_of_succ_lt_succ hi)

theorem make_digits (same : ds.length = cs.length)
    (bounds : ∀ i, (hi : i < ds.length) → cs[i]'(hi.trans_eq same) < ds[i]) :
    Digits ds cs := by
  induction ds generalizing cs with
  | nil =>
    cases cs with
    | nil => exact .nil
    | cons => simp at same
  | cons d ds ih =>
    cases cs with
    | nil => simp at same
    | cons c cs =>
      refine .cons (bounds 0 (Nat.succ_pos _)) (ih (Nat.succ.inj same) ?_)
      intro i hi
      exact bounds (i+1) (Nat.succ_lt_succ hi)

abbrev Coord (ds : List ℕ) := (i : Fin ds.length) → Fin (ds.get i)

namespace Coord
variable {x y : Coord ds}

def digits (x : Coord ds) := List.ofFn (fun i => (x i).val)

@[simp] theorem length (x : Coord ds) : (digits x).length = ds.length := List.length_ofFn

theorem get (x : Coord ds) (i : Fin ds.length) :
    (digits x)[i.val]'(i.isLt.trans_eq (length x).symm) = (x i).val := by
  simp [digits]

theorem in_bounds (x : Coord ds) : Digits ds (digits x) := by
  apply make_digits (length x).symm
  intro i hi
  rw [get x ⟨i,hi⟩]
  exact (x ⟨i,hi⟩).isLt

theorem injective : Function.Injective (digits (ds := ds)) := by
  intro x y eq
  funext i
  apply Fin.ext
  rw [← get,← get]
  exact List.getElem_of_eq eq _

def read (a : Digits ds cs) : Coord ds :=
  fun i => ⟨cs[i.val]'(i.isLt.trans_eq a.lengths),digit_at a _ i.isLt⟩

@[simp] theorem digits_read (a : Digits ds cs) : digits (read a) = cs := by
  apply List.ext_getElem ((length (read a)).trans a.lengths)
  intro i hi _
  rw [get _ ⟨i,hi.trans_eq (length _)⟩]
  rfl

def index (x : Coord ds) : Fin ds.prod := ⟨position ds (digits x),(in_bounds x).bound⟩

theorem index_injective : Function.Injective (index (ds := ds)) := by
  intro x y e
  exact injective ((in_bounds x).unique (in_bounds y) (congrArg Fin.val e))

def unpack : List ℕ → ℕ → List ℕ
  | [], _ => []
  | _::ds, i => i / ds.prod :: unpack ds (i % ds.prod)

theorem unpack_valid (hi : i < ds.prod) :
    Digits ds (unpack ds i) ∧ position ds (unpack ds i) = i := by
  induction ds generalizing i with
  | nil =>
    have he : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    exact ⟨.nil,he.symm⟩
  | cons d ds ih =>
    rw [List.prod_cons] at hi
    have hp := Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt hi)
    obtain ⟨valid,eq⟩ := ih (Nat.mod_lt i hp)
    rw [unpack,position,eq]
    exact ⟨.cons ((Nat.div_lt_iff_lt_mul hp).mpr hi) valid,Nat.div_add_mod' i ds.prod⟩

def coordinate (i : Fin ds.prod) : Coord ds := read (unpack_valid i.isLt).1

@[simp] theorem index_coordinate (i : Fin ds.prod) : index (coordinate i) = i := by
  apply Fin.ext
  simp only [index,coordinate,digits_read,(unpack_valid i.isLt).2]

@[simp] theorem coordinate_index (x : Coord ds) : coordinate (index x) = x :=
  index_injective (index_coordinate _)

def order (ds : List ℕ) : Coord ds ≃ Fin ds.prod :=
  ⟨index,coordinate,coordinate_index,index_coordinate⟩

theorem decode_at (i : Fin ds.prod) (p fuel : ℕ) (hp : 0 < p) (hf : ds.length ≤ fuel)
    (bs : Buffer ℕ) (hb : ds.length = bs.length) :
    Kernels.decode.run p fuel {} (ds,i.val,bs,()) =
      ((ds,i.val,(digits (coordinate i)).map some,()),.ok ()) := by
  rw [Decode.execute hp {} _ _ _ hf]
  have eq := Decode.decode_position hb (in_bounds (coordinate i))
  rw [show position ds (digits (coordinate i)) = i.val from
    congrArg Fin.val (index_coordinate i)] at eq
  rw [eq]
  rfl

end Coord
end AtgCheck.Zig.Dense
