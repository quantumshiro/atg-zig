import AtgCheck.HalfNormalize

/-! Re-enter the placement theorem on the surviving high and low bits.
Changing their representation is allowed via any fixed bijection. -/
noncomputable section
namespace AtgCheck.Halving
open Finset Dose
open scoped BigOperators Classical
variable {A B C D R n x m k N X F z y : ℝ} {r : ℕ}
open Repack Walsh
variable {J P T H I : Type} [Field H] [Fintype J] [Fintype P] [Fintype T]
  [Fintype H] [Fintype I] {q : ℕ} {u : J × P → ℝ}

def expose (e : H × Bits I ≃ P) (u : J × P → ℝ) (j : J) : Rows H I :=
  fun v i => u (j,e (v,i))

theorem Budget.again [Nonempty J] [Nonempty T]
    (e : H × Bits I ≃ P) (hu : Budget m D ((size J P:ℝ)*x) u)
    (hm : 0≤m) (hx : 0<x) (hD : 1≤D) (large : D^2≤2^r)
    (N : Network J) (order : Fin q × Fin (2^r) ≃ H)
    {M : T → H →+ Bits I} (sm : Smooth M (1/(↑(2^r : ℕ)))) :
    ∃ c p, Balanced N (expose e u) M (2^r) x D c p := by
  have h := hu.transport e
  rw [size,← Fintype.card_congr e] at h
  obtain ⟨ha,b,first,second⟩ := h.normalize hm
  simp only [prod_avg] at ha b first second
  exact balance N order sm hx hD large ha b first second

theorem Budget.reindex [Nonempty J] [Nonempty P]
    (hu : Budget m D X u) : Budget m D ((size J P:ℝ)*(X/size J P)) u := by
  rwa [mul_div_cancel₀ _ (by positivity : (size J P:ℝ)≠0)]

end AtgCheck.Halving
