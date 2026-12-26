import AtgCheck.ZigCombinations

/-! An unbounded, executable rank bijection. This definition has
no machine-width or representability hypothesis. The source-level
algorithms will be matched to both directions. -/
namespace AtgCheck.Zig
open Kernels
namespace Combinations
variable {p n l i j k x y : ℕ} {xs ys : List ℕ}

def unrank (l : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | m+1, k+1, i =>
    if i < m.choose k then l :: unrank (l+1) m k i
    else unrank (l+1) m (k+1) (i - m.choose k)
  | _, _, _ => []

lemma shift (h : l < n) (g : Good n (l+1) xs) (len : xs.length = k+1) :
    rank n l xs = (n-(l+1)).choose k + rank n (l+1) xs := by
  cases xs with
  | nil => simp at len
  | cons x xs =>
    have e := Nat.succ.inj len
    have v := first_le (n := n) g.1 (k+1)
    have q := partition h k
    rw [rank,rank,e]
    unfold skip
    omega

theorem unrank_valid (l m k i : ℕ) (h : i < m.choose k) :
    let xs := unrank l m k i
    Good (l+m) l xs ∧ xs.length = k ∧ rank (l+m) l xs = i := by
  induction m generalizing l k i with
  | zero =>
    cases k with
    | zero => simp [unrank,Good,rank]; simp at h; exact h.symm
    | succ => simp at h
  | succ m ih =>
    cases k with
    | zero => simp [unrank,Good,rank]; simp at h; exact h.symm
    | succ k =>
      rw [unrank]
      have e : l + (m+1) = l+1+m := by omega
      have b : l+1+m-(l+1) = m := by omega
      by_cases u : i < m.choose k
      · rw [if_pos u,e]
        obtain ⟨g,w,r⟩ := ih (l+1) k i u
        exact ⟨⟨le_rfl,by omega,g⟩,congrArg Nat.succ w,by rw [rank,r]; simp [skip]⟩
      rw [if_neg u,e]
      rw [Nat.choose_succ_succ'] at h
      obtain ⟨g,w,r⟩ := ih (l+1) (k+1) (i-m.choose k) (by omega)
      refine ⟨g.weaken (Nat.le_succ l),w,?_⟩
      rw [shift (by omega) g w,b,r]
      omega

abbrev Words (n l k : ℕ) := {xs : List ℕ // Good n l xs ∧ xs.length = k}

theorem unrank_spec (lo : l ≤ n) (h : i < (n-l).choose k) :
    let xs := unrank l (n-l) k i
    Good n l xs ∧ xs.length = k ∧ rank n l xs = i := by
  simpa only [Nat.add_sub_of_le lo] using unrank_valid l (n-l) k i h

def order (n l k : ℕ) (lo : l ≤ n) : Words n l k ≃ Fin ((n-l).choose k) where
  toFun a := ⟨rank n l a.val,by simpa only [a.property.2] using a.property.1.rank_bound⟩
  invFun r := ⟨unrank l (n-l) k r,
    (unrank_spec lo r.isLt).1,(unrank_spec lo r.isLt).2.1⟩
  left_inv a := by
    have e : rank n l a.val < (n-l).choose k := by
      simpa only [a.property.2] using a.property.1.rank_bound
    obtain ⟨g,w,r⟩ := unrank_spec lo e
    exact Subtype.ext (unique g a.property.1 (w.trans a.property.2.symm) r)
  right_inv i := Fin.ext (unrank_spec lo i.isLt).2.2

theorem order_lt (n l k : ℕ) (lo : l ≤ n) (a b : Words n l k) :
    order n l k lo a < order n l k lo b ↔ a.val < b.val :=
  lex a.property.1 b.property.1 (a.property.2.trans b.property.2.symm)

end Combinations
end AtgCheck.Zig
