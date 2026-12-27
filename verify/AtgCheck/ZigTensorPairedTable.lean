import AtgCheck.ZigTensorPairing
import AtgCheck.ZigTensors

/-! The physical index calculation realizes multiplication at paired
coordinates. Use the same arithmetic and allocation models as Tensor.inner. -/
namespace AtgCheck.Zig.Dense.Ten
open Coord
variable {ds es : List ℕ} {K R : Type} [Ring R]

def pairedTable (same : ds.length = es.length) (X : Table ds R) (Y : Table es R) :
    Table (paired ds es) R := fun u =>
  X (split same u).1 * Y (split same u).2

theorem paired_entry (same : ds.length = es.length) (X : Table ds R) (Y : Table es R)
    (x : Coord ds) (y : Coord es) :
    pairedTable same X Y (pair same (x,y)) = X x * Y y := by
  rw [pairedTable,split_pair]

theorem paired_coeff (same : ds.length = es.length) (X : Table ds R) (Y : Table es R)
    (i : ℕ) (hi : i < (paired ds es).prod) :
    coeff (pairedTable same X Y) i = multiplied ds es (coeff X) (coeff Y) i := by
  let u := coordinate (ds := paired ds es) ⟨i,hi⟩
  have hu : digits u = unpack (paired ds es) i := digits_read _
  rw [coeff_eq _ hi,pairedTable,multiplied]
  change X (split same u).1 * Y (split same u).2 = _
  rw [← coeff_index X (split same u).1,← coeff_index Y (split same u).2]
  simp only [index,digits_fst,digits_snd,hu,selectX,selectY]

def ProductLaw (p fuel : ℕ) (f : Links K) (allow : Stop → Prop) (rep : K → R → Prop) :=
  ∀ (h : Heap K) d e (ds es : List ℕ) (X : Table ds R) (Y : Table es R) owner
    (same : ds.length = es.length),
    Represents p rep h d X → Represents p rep h e Y → ds.length ≤ fuel →
    Operation p h owner (paired ds es) allow rep (coeff (pairedTable same X Y))
      (product.run p fuel (links p fuel f) (d,owner,e,()) h)

theorem all_products : All @ProductLaw := by
  apply specialize
  intro K R inst p fuel f allow rep law errors h d e ds es X Y owner same hd he hf
  have a := product_correct p fuel f h d e ds es owner allow rep
    (coeff X) (coeff Y) law errors hd he hf
  dsimp only at a
  rw [if_neg (not_not.mpr same)] at a
  exact a.congr (paired_coeff same X Y)

end AtgCheck.Zig.Dense.Ten
