import AtgCheck.Expansion

/-!
## Definition 5.1 and OpenAI's comparison over the rationals

The target can have arbitrary rational entries. Only the supply must
have dyadic entries. The reverse direction includes all site maps,
spectators, powers and subsequent rational restrictions in AsymptoticOrder.
-/
noncomputable section
namespace AtgCheck.Paper
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter
open scoped Classical Pointwise
variable {S T X Y Z : Type} [Fintype X] [Fintype Y] {u : X → ℚ} {L : Layout S X}
  {v : Obj ℚ S} {q k r p n : ℕ}

namespace Kernel
variable {K : X → Z → ℚ}
omit [Fintype X] in
lemma product (h : ∀ x z, Coeff q (K x z)) (a : Fin n → X) (y : Fin n → Z) :
    Coeff (q*n) (∏ j, K (a j) (y j)) := by
  have t := Coeff.prod (b := fun _ : Fin n => q) (fun j => h (a j) (y j))
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_comm n q] using t

lemma log_power (hx : Fintype.card X ≤ 2^p) (n : ℕ) :
    Nat.clog 2 (Nat.card (Fin n → X)) ≤ p*n := by
  rw [Nat.card_eq_fintype_card]
  exact (Nat.clog_le_iff_le_pow (by decide)).mpr (power_card hx n)

lemma bounded (hx : Fintype.card X ≤ 2^p) (h : ∀ x z, Coeff q (K x z))
    {w : (Fin n → X) → ℚ} (hw : ∀ x, Coeff (r*n) (w x)) (y : Fin n → Z) :
    Coeff ((p+r+q)*n) (act K n w y) := by
  apply Coeff.sum (m := r*n + q*n) (fun x => (hw x).mul (product h x y))
  have := log_power hx n
  simp only [add_mul]; omega

lemma post_near {I : Type} [Fintype I] (hx : Fintype.card X ≤ 2^p)
    (h : ∀ x z, Coeff q (K x z)) {a : (Fin n → X) → ℚ} {w : I → (Fin n → X) → ℚ}
    {d : I → ℤ} (ht : ∀ x, Near ((k+p+q+1)*n) (a x) (∑ i, 2^d i * w i x))
    (y : Fin n → Z) :
    Near (k*n) (act K n a y) (∑ i, 2^d i * act K n (w i) y) := by
  have ins (x : Fin n → X) := (ht x).mul_coeff (product h x y)
    (show (k+p)*n + q*n ≤ (k+p+q+1)*n by simp only [add_mul]; omega)
  have sum := Near.sum (n := k*n) ins (by rw [add_mul]; exact Nat.add_le_add_left (log_power hx n) _)
  simp only [act, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i x => (2:ℚ)^d i * _)]
  simp only [mul_comm (∏ j, K _ _), Finset.sum_mul] at sum
  simpa only [← mul_assoc] using sum

end Kernel

theorem Expansion.post [Fintype Z] {f : S → T}
    {M : Layout T Y} {N : Layout T Z} {s : Y → ℚ} {z : Z → ℚ}
    (h : Expansion L u v)
    (res : ((Raw.of M s).obj * Obj.map f (Raw.of L u).obj).Res (Raw.of N z).obj) :
    Sequence N z ((Raw.of M s).obj * Obj.map f v) := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨K,D,q,hd,hk,hz,eq,applyRes⟩ := Kernel.extract res
  let p := Nat.clog 2 (Fintype.card X)
  let b := Nat.clog 2 (Fintype.card Z)
  let Q := p+r+q+b+1
  have hx : Fintype.card X ≤ 2^p := (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
  have hy : Fintype.card Z ≤ 2^b := (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
  refine ⟨Q,by unfold Q; omega,fun ε he k => ?_⟩
  filter_upwards [hr ε he (k+p+q+1) (by omega)] with n hn
  obtain ⟨I,_,hi,w,d,hw,hs,near⟩ := hn
  have target (y : Fin n → Z) :
      Kernel.act K n (tpow u n) y = D^n * tpow z n y := by
    rw [Kernel.pure_power eq, power_scale]
  refine ⟨D^n,pow_ne_zero _ hd,
    power_card (p := Q) (hy.trans (Nat.pow_le_pow_right (by decide) (by unfold Q; omega))) n,
    fun y => ?_,I,inferInstance,hi,fun i => Kernel.act K n (w i),d,
    fun i y => ?_,fun i => ?_,fun y => ?_⟩
  · rw [← power_scale]
    exact (power_coeff hz n y).mono (Nat.mul_le_mul_right _ (by unfold Q; omega))
  · exact (Kernel.bounded hx hk (hw i) y).mono (Nat.mul_le_mul_right _ (by unfold Q; omega))
  · rw [mul_pow, ← map_pow]
    exact ((Obj.Res.refl _).mul ((hs i).map f)).trans (applyRes n (w i))
  · rw [← target]
    exact Kernel.post_near hx hk near y

theorem Expansion.order (h : Expansion L u v) : AsymptoticOrder {(Raw.of L u).obj} {v} := by
  intro T _ _ f m x hx s z res
  rw [Set.image_singleton, Set.singleton_pow, Set.mem_singleton_iff] at hx
  subst x
  rw [Set.image_singleton, Set.singleton_pow, Set.singleton_mul_singleton]
  by_cases hm : m = 0
  · subst m
    rw [pow_zero] at res ⊢
    exact AsymptoticSpan.res ⟨_,Set.mem_singleton _,res⟩
  obtain ⟨A,rfl⟩ := s.exists_rep
  obtain ⟨B,rfl⟩ := z.exists_rep
  let := Fintype.ofFinite A.X
  let := Fintype.ofFinite B.X
  rw [← map_pow, ← Raw.power_obj] at res
  rw [← map_pow]
  exact ((h.pow (Nat.pos_of_ne_zero hm)).post
    (s := A.val) (M := A.lay) (z := B.val) (N := B.lay) res).toSpan

variable [Fintype S] [Nonempty S] {M : Layout S Y} {a : Y → ℚ}

theorem to_order (hv : ∀ y, Height r (a y)) (h : Compare L u M a) :
    AsymptoticOrder {(Raw.of L u).obj} {(Raw.of M a).obj} :=
  (h.expansion hv).order

/-- Equivalence on fixed bases, including degenerate and zero tensors. -/
theorem compare_iff (hv : ∀ y, Height r (a y)) :
    Compare L u M a ↔ AsymptoticOrder {(Raw.of L u).obj} {(Raw.of M a).obj} :=
  ⟨to_order hv, of_order hv⟩

end AtgCheck.Paper
