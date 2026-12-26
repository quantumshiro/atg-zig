import AtgCheck.ZigCombinationEquiv
import AtgCheck.ZigSubset
import AtgCheck.ZigSubsetIndex

/-! Source-level ranking and unranking implement opposite directions
of a single order-preserving equivalence. The output buffer may start
with arbitrary contents. -/
namespace AtgCheck.Zig
open Kernels
namespace Combinations
variable {p n l i j k x y : ℕ} {xs ys : List ℕ}

def Bijection (encode : Fn Rank .word) (decode : Pointer.Program Kernels.Subset .void) : Prop :=
  ∀ p fuel f (n k : ℕ) (bs : Buffer ℕ), 0 < p → p ≤ 64 → Fits p n → n ≤ fuel →
    bs.length = k → Fits p (n.choose k) →
    let e := order n 0 k (Nat.zero_le n)
    (∀ a : Words n 0 k, encode.run p fuel (Choose.link p fuel f) (n,a.val,()) =
      ((n,a.val,()),.ok (e a).val)) ∧
    (∀ i : Fin (n.choose k), decode.run p fuel (Choose.link p fuel f) (n,i.val,bs,()) =
      ((n,i.val,(e.symm i).val.map some,()),.ok ())) ∧
    (∀ a b, e a < e b ↔ a.val < b.val)

theorem source_order : Bijection subsetIndex subset := by
  intro p fuel f n k bs hp hw hn budget len fit e
  refine ⟨?_,?_,order_lt _ _ _ _⟩
  · intro a
    rw [SubsetIndex.execute hp hw hn]
    have t : Fits p (n.choose a.val.length) := by rw [a.property.2]; exact fit
    have s := (SubsetIndex.success p n a.val (e a).val).mpr ⟨a.property.1,t,rfl⟩
    rw [s]
  intro i
  have h := Subset.execute hp hw hn budget f i.val bs
  unfold Fits at fit
  rw [Subset.Report,len,if_pos fit,if_pos i.isLt] at h
  obtain ⟨xs,g,w,r,out⟩ := h
  have a := (e.symm i).property
  have u : rank n 0 (e.symm i).val = i.val := congrArg Fin.val (e.apply_symm_apply i)
  have eq := unique g a.1 (w.trans a.2.symm) (r.trans u.symm)
  exact eq ▸ out

end Combinations
end AtgCheck.Zig
