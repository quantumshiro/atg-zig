import AtgCheck.S16Obstruction
import AtgCheck.SharedPower

/-! Relating the power indices to the actual OpenAI bundles with
repeated ports. These equivalences preserve both the layout and
the Frobenius norm. -/
noncomputable section
namespace AtgCheck.Transfer
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate TensorRate.Copy
open scoped Classical
open Finset PerCopy
variable {S I J : Type} {t q b : ℕ} {E : ℝ}

namespace Target
variable (B : Bundle S)

def index (t : ℕ) : (copies B t).Index ≃ Entries B.Index t where
  toFun v i j := v (i,j)
  invFun x p := x p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

def power (t : ℕ) := tensor (fun _ : Fin t => B.Y ℂ)

lemma power_eq (v : (copies B t).Index) :
    (copies B t).Y ℂ v = power B t (index B t v) := by
  change (∏ j : Fin t × B.J, shared (B.P j.2) (B.A j.2) ℂ (v j)) = _
  rw [Fintype.prod_prod_type]
  rfl

lemma real (t : ℕ) (v : Entries B.Index t) :
    Robust.DivBy (power B t v) 0 := by
  obtain ⟨w,rfl⟩ := (index B t).surjective v
  rw [←power_eq]
  rcases Barrier.binary (copies B t) w (K:=ℂ) with e|e
  · rw [e];exact Robust.DivBy.zero _
  rw [e];exact Robust.DivBy.one

def reindex (t : ℕ) (x : Entries B.Index t → ℂ) := x ∘ index B t

lemma add {x g l : Entries B.Index t → ℂ} (h : power B t = x+l+g) :
    (copies B t).Y ℂ = reindex B t x + reindex B t l + reindex B t g := by
  funext i
  rw [power_eq,h]
  rfl

lemma norm (x : Entries B.Index t → ℂ) : square (reindex B t x) = square x :=
  Fintype.sum_equiv (index B t) _ _ (fun _ => rfl)

lemma norm_ge (t : ℕ) : 1 ≤ square ((copies B t).Y ℂ) := by
  obtain ⟨i,h⟩ := (copies B t).unit ℂ
  have b := single_le_sum (f:=fun i => ‖(copies B t).Y ℂ i‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  simpa only [square,h,norm_one,one_pow] using b

lemma format (x : Entries B.Index t → ℂ) :
    tensorObj (copies B t).layout (reindex B t x) = tensorObj (B.layout.pow t) x := by
  apply Raw.obj_eq.mpr
  refine .inl ⟨index B t,?_,fun _ => rfl⟩
  intro s i j h a k u hs
  exact h (a,k) u hs

end Target

theorem square_eq [Fintype I] (x : I → ℂ) : fro x = Real.sqrt (square x) := by
  simp only [fro,finsum_eq_sum_of_fintype,square]

theorem square_le [Fintype I] (x : I → ℂ) (h : square x ≤ E) :
    fro x ≤ Real.sqrt E := by rw [square_eq]; exact Real.sqrt_le_sqrt h

end AtgCheck.Transfer
