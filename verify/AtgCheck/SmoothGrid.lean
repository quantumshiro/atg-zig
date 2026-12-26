import AtgCheck.SizeTotal
import AtgCheck.CosetMean

/-! Group counts, neighboring sizes and the local average cap for the
exact dyadic choice R=2^r, t(v)=2^(r-b(v)). -/
noncomputable section
namespace AtgCheck.Repack
open Finset
open scoped BigOperators Classical
variable {V : Type}
namespace Network
variable {N : Network V} {r : ℕ} {a : V → ℝ} {x : ℝ} {b c : V → ℕ}
variable {H : Type}

def sizes (r : ℕ) (b : V → ℕ) (v : V) := 2^(r-b v)

lemma factor (h : N.Feasible r x a b) (v) : 2^b v*sizes r b v=2^r := by
  rw [sizes,← pow_add,Nat.add_sub_of_le (h.cap v)]

def grid {q : ℕ} (e : Fin q × Fin (2^r) ≃ H) (h : N.Feasible r x a b) : Grid H V where
  R := 2^r
  rpos := by positivity
  Q := q
  order := e
  t := sizes r b
  tpos _ := by unfold sizes;positivity
  divides v := ⟨2^b v,by rw [mul_comm,factor h]⟩

variable {q : ℕ} (e : Fin q × Fin (2^r) ≃ H) (h : N.Feasible r x a b)

lemma digit_count (v) : (grid e h).low v=2^b v := by
  apply Nat.eq_of_mul_eq_mul_right ((grid e h).tpos v)
  rw [Grid.factor]
  exact (factor h v).symm

lemma ratio (v w) (n : N.near v w) :
    (grid e h).t v ≤ 4*N.d*(grid e h).t w := by
  change 2^(r-b v) ≤ 4*N.d*2^(r-b w)
  rw [← N.scale,← pow_add]
  have u := h.slope _ _ n
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma local_cap (v) : ((grid e h).t v:ℝ)*a v ≤ (grid e h).R*x := by
  have g : (((grid e h).t v:ℝ)*2^b v) = (grid e h).R := by
    rw [mul_comm]
    exact_mod_cast factor h v
  rw [← g,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.price v) (by positivity)

variable [Fintype V]

theorem bases (t : N.Tight x a b) (hx : 0<x) (ha : ∀ v, 0≤a v)
    (budget : ∑ v, a v ≤ Fintype.card V*x) :
    Fintype.card V ≤ ∑ v, (grid e h).low v ∧
      (∑ v, (grid e h).low v) ≤ 6*Fintype.card V := by
  simp only [digit_count]
  refine ⟨?_,six t hx ha budget⟩
  simpa using sum_le_sum (s:=univ) (fun v _ => Nat.one_le_pow (b v) 2 (by decide))

end Network
end AtgCheck.Repack
