import AtgCheck.RelaxBound

/-! Summing a local certificate replaces the geometric series over
distances. Both orientations contribute d copies of every load. -/
noncomputable section
namespace AtgCheck.Repack
open Finset
open scoped BigOperators Classical
variable {V : Type}
namespace Network
variable {N : Network V} {r : ℕ} {a : V → ℝ} {x : ℝ} {b c : V → ℕ}

def incident (N : Network V) (g : V → ℝ) (v : V) :=
  ∑ i, (g (N.e (v,i)).1 + g (N.e.symm (v,i)).1)

lemma nonneg {g : V → ℝ} (p : ∀ v, 0 ≤ g v) (v) : 0 ≤ N.incident g v :=
  sum_nonneg fun _ _ => add_nonneg (p _) (p _)

lemma one {g : V → ℝ} (p : ∀ v, 0 ≤ g v) {v w} (n : N.near v w) :
    g w ≤ N.incident g v := by
  have h (i : Fin N.d) :
      g (N.e (v,i)).1 + g (N.e.symm (v,i)).1 ≤ N.incident g v :=
    single_le_sum (f:=fun i => g (N.e (v,i)).1 + g (N.e.symm (v,i)).1)
      (fun _ _ => add_nonneg (p _) (p _)) (mem_univ _)
  rcases n with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact (le_add_of_nonneg_right (p _)).trans (h i)
  · exact (le_add_of_nonneg_left (p _)).trans (h i)

theorem allowance (t : N.Tight x a b) (hx : 0≤x) (ha : ∀ v, 0≤a v) (v : V) :
    (4*N.d:ℝ)*(2^b v*x) ≤ 4*N.d*(x+2*a v)+N.incident (fun u => 2^b u*x) v := by
  have p (u) : 0 ≤ 2^(b u)*x := by positivity
  have y := nonneg (N:=N) p v
  have u := ha v
  rcases t v with h|h|⟨w,n,e⟩
  · rw [h,pow_zero,one_mul]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) y
  · by_cases z : b v=0
    · rw [z,pow_zero,one_mul]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) y
    have eq : (2:ℝ)^b v = 2^(b v-1)*2 := by
      rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [eq]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) y
  · have q := one p n
    have r : (2:ℝ)^N.l = 4*N.d := by exact_mod_cast N.scale
    simp only [e,pow_add,r] at q
    exact (le_of_eq (by ring : (4*N.d:ℝ)*(2^b v*x)=2^b v*(4*N.d)*x)).trans
      (q.trans (le_add_of_nonneg_left (by positivity)))

variable [Fintype V]

theorem sum_incident (N : Network V) (g : V → ℝ) :
    ∑ v, N.incident g v = (2*N.d:ℝ)*∑ v, g v := by
  have out (e : V × Fin N.d ≃ V × Fin N.d) :
      (∑ v, ∑ i, g (e (v,i)).1) = N.d * ∑ v, g v := by
    have h := Equiv.sum_comp e (fun y => g y.1)
    simpa only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_sum] using h
  simp only [incident,sum_add_distrib,out]
  ring

theorem six (t : N.Tight x a b) (hx : 0<x) (ha : ∀ v, 0≤a v)
    (budget : ∑ v, a v ≤ Fintype.card V*x) :
    (∑ v, (2:ℕ)^b v) ≤ 6*Fintype.card V := by
  have u := sum_le_sum (s:=univ) (fun v _ => allowance t hx.le ha v)
  simp only [sum_add_distrib,← mul_sum,← sum_mul,sum_incident,sum_const,card_univ,nsmul_eq_mul] at u
  have d : 0<(N.d:ℝ) := by exact_mod_cast N.positive
  have z : (∑ v, (2:ℝ)^b v) ≤ 6*Fintype.card V := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<N.d*x by positivity)
    linarith only [u,mul_le_mul_of_nonneg_left budget d.le]
  exact_mod_cast z

end Network
end AtgCheck.Repack
