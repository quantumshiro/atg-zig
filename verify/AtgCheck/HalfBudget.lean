import AtgCheck.HalfEnvelope

/-! A division-free version of (10.5). The entry at each position may
equal m. A zero incident degree or unused lane needs no special case. -/
noncomputable section
namespace AtgCheck.Halving
open Finset Dose
open scoped BigOperators Classical
variable {A B C D R n x m k N X F z y : ℝ} {r : ℕ}
open Repack
variable {W L I K : Type} [Fintype W] [Fintype L] [Fintype I] [Fintype K]
  {d : ℕ} {w : W → L → Fin d → ℝ} {l : W → L → ℝ}
  {f : I → ℝ} {j : I → K → W × L} {a b : ℝ}
variable {J P : Type} [Fintype J] [Fintype P] {s : Slices W J K L P} {u : J × P → ℝ}

structure Budget (m D X : ℝ) (u : J × P → ℝ) : Prop where
  minimum : ∀ j, m ≤ u j
  total : ∑ j, u j ≤ X
  first : ∀ j, (Fintype.card J:ℝ)*(∑ p, u (j,p)) ≤ D*X
  second : (size J P:ℝ)*(∑ j, u j^2) ≤ (D*X)^2

theorem initial (hm : 0≤m) (hD : 1≤D) (h : ∀ j, m≤u j) (b : ∀ j, u j≤z)
    (bound : (size J P:ℝ)*z≤X) : Budget m D X u := by
  have e := sum_le_sum (s:=univ) (fun i _ => b i)
  have g := sum_le_sum (s:=univ) (fun i _ =>
    pow_le_pow_left₀ (hm.trans (h i)) (b i) 2)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod] at e g
  have t : ∑ i, u i ≤ X := e.trans bound
  have pos := (sum_nonneg (s:=univ) fun i _ => hm.trans (h i)).trans t
  have a := bound.trans (le_mul_of_one_le_left pos hD)
  refine ⟨h,t,?_,?_⟩
  · intro j
    have i := sum_le_sum (s:=univ) (fun p _ => b (j,p))
    rw [sum_const,card_univ,nsmul_eq_mul] at i
    apply le_trans (mul_le_mul_of_nonneg_left i (Nat.cast_nonneg _))
    rw [← mul_assoc,← Nat.cast_mul]
    exact a
  · apply (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (size J P))).trans
    rw [← mul_assoc,← pow_two,← mul_pow]
    exact pow_le_pow_left₀ ((sum_nonneg fun i _ => hm.trans (h i)).trans e) a 2

theorem Budget.overhead (bu : Budget m D X u) :
    (size J P:ℝ)*m ≤ X := by
  have g := sum_le_sum (s:=univ) (fun i _ => bu.minimum i)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod] at g
  exact g.trans bu.total

theorem Budget.unit [Nonempty J] [Nonempty P] (bu : Budget m D X u) :
    m ≤ X/(size J P:ℝ) := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact bu.overhead

theorem Parameters.update [Nonempty W] [Nonempty K] (p : Parameters r A B C D R)
    (rep : Estimates n R D x C z l w)
    (hl : ∀ i t, m≤l i t) (h : Local s.get a m (Function.uncurry l) u)
    (hu : ∀ j, m≤u j) (uses : Uses s.get b)
    (ha : 0≤a) (hn : 0≤n) (hm : 0≤m) (hx : m≤x)
    (stay : Repack.size J P ≤ Repack.size W L)
    (first : a*((Fintype.card W:ℝ)+Fintype.card J*Fintype.card K) ≤ A*Fintype.card W)
    (second : (2*a)^2*Fintype.card K*b ≤ A^2)
    (cost : (∑ j, u j) ≤ n*x/2) :
    Budget m D (n*x/2) u :=
  ⟨hu,cost,p.first rep (fun i t => hm.trans (hl i t)) h ha hn hm hx stay first,
    p.second rep hl h (fun j => hm.trans (hu j)) uses ha hn hm hx stay second⟩

end AtgCheck.Halving
