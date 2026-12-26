import AtgCheck.ZigGroupRun
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The mathematical result is one product per group, in the
original order of the sites. Empty groups have size one. -/
namespace AtgCheck.Zig.Group

def ValidGroups (n : ℕ) (ds gs : List ℕ) : Prop :=
  ds.length = gs.length ∧ (∀ d ∈ ds, 0 < d) ∧ ∀ g ∈ gs, g < n

def product : List ℕ → List ℕ → ℕ → ℕ
  | d::ds, g::gs, j => (if j = g then d else 1) * product ds gs j
  | _, _, _ => 1

def values (v : ℕ → ℕ) (ds gs : List ℕ) (j : ℕ) := v j * product ds gs j

variable {n d g : ℕ} {ds gs : List ℕ}

theorem valid_cons :
    ValidGroups n (d::ds) (g::gs) ↔ g < n ∧ 0 < d ∧ ValidGroups n ds gs := by
  simp [ValidGroups,and_assoc,and_left_comm]

theorem positive (h : ValidGroups n ds gs) (j : ℕ) : 0 < product ds gs j := by
  induction ds generalizing gs with
  | nil => simp [product]
  | cons d ds ih =>
    cases gs with
    | nil => simp [product]
    | cons g gs =>
      obtain ⟨_,hd,h⟩ := valid_cons.mp h
      rw [product]
      exact Nat.mul_pos (by split <;> omega) (ih h)

theorem total (h : ValidGroups n ds gs) :
    (∏ i ∈ Finset.range n, product ds gs i) = ds.prod := by
  induction ds generalizing gs with
  | nil => simp [product]
  | cons d ds ih =>
    cases gs with
    | nil => simp [ValidGroups] at h
    | cons g gs =>
      obtain ⟨hg,_,h⟩ := valid_cons.mp h
      simp only [product,Finset.prod_mul_distrib,ih h,List.prod_cons]
      rw [Finset.prod_eq_single_of_mem g (Finset.mem_range.mpr hg) (by intro j _ h; simp [h]),if_pos rfl]

theorem by_group (ds gs : List ℕ) (j : ℕ) :
    product ds gs j =
      (((ds.zip gs).filter (fun a => j == a.2)).map Prod.fst).prod := by
  induction ds generalizing gs with
  | nil => simp [product]
  | cons d ds ih =>
    cases gs with
    | nil => simp [product]
    | cons g gs =>
      rw [product,ih]
      by_cases e : j = g <;> simp [e]

theorem adjust (v : ℕ → ℕ) (d g : ℕ) (ds gs : List ℕ) :
    values v (d::ds) (g::gs) = values (pushed v g d) ds gs := by
  funext j
  by_cases e : j = g <;> simp [values,product,pushed,e,mul_assoc]

theorem grows (h : ValidGroups n ds gs) (v : ℕ → ℕ) (j : ℕ) :
    v j ≤ values v ds gs j := Nat.le_mul_of_pos_right _ (positive h j)

end AtgCheck.Zig.Group
