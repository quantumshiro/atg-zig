import AtgCheck.S16Digits

/-! Simultaneous control on substitution, translation of the radix,
and perturbation at radix two. H is the coefficient mass bound. -/
noncomputable section
namespace AtgCheck.Transfer
open Finset Radix
open scoped Classical ComplexConjugate
variable {s d e h : ℕ} {M A H U : ℝ} {f g : ℂ → ℂ} {x y : ℂ}

structure Rounded (s : ℕ) (A : ℝ) (d : ℕ) (H : ℝ) (x : ℂ) (f : ℂ → ℂ) : Prop where
  digital : Digital (d*s) (H*mass s^d) f
  pos : 0 ≤ H
  before : ‖x‖ ≤ H*A^d
  after : ‖f 2‖ ≤ H*A^d
  error : ‖x-f 2‖ ≤ d * unit s * (H*A^d)

namespace Rounded

theorem mono (p : Rounded s A d H x f) (ha : 1 ≤ A) (he : d ≤ e) (hu : H ≤ U) :
    Rounded s A e U x f := by
  have hp := p.pos
  have up := hp.trans hu
  have u := positive s
  have m := mass_one s
  have j : H*A^d ≤ U*A^e := by gcongr
  exact ⟨p.digital.mono (by gcongr) (by gcongr), hp.trans hu,
    p.before.trans j,p.after.trans j,p.error.trans (by gcongr)⟩

theorem atom (hp : 0 ≤ M) (hm : M ≤ 2^s) (h : ‖x‖ ≤ M) :
    ∃ f : ℂ → ℂ, Rounded s (M+1) 1 1 x f := by
  obtain ⟨f,d,he⟩ := complex_digits s x (h.trans hm)
  have a : ‖f 2‖ ≤ M+1 := by
    rw [norm_sub_rev] at he
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add (he.trans (small s)) h).trans_eq (add_comm ..))
  refine ⟨f,by simpa,zero_le_one,by simpa using h.trans (le_add_of_nonneg_right zero_le_one),
    by simpa,?_⟩
  simp only [Nat.cast_one,one_mul,pow_one]
  exact he.trans (le_mul_of_one_le_right (positive s).le (by linarith))

theorem int (s : ℕ) (A : ℝ) (z : ℤ) :
    Rounded s A 0 z.natAbs z (fun _ => z) := by
  refine ⟨Digital.constant (Gaussian.int _) (by simp),by positivity,
    by simp,by simp,by simp⟩

theorem add (p : Rounded s A d H x f) (q : Rounded s A d U y g) :
    Rounded s A d (H+U) (x+y) (fun z => f z+g z) := by
  refine ⟨by rw [add_mul]; exact p.digital.add q.digital, add_nonneg p.pos q.pos,?_,?_,?_⟩
  · rw [add_mul]
    exact (norm_add_le ..).trans (add_le_add p.before q.before)
  · rw [add_mul]
    exact (norm_add_le ..).trans (add_le_add p.after q.after)
  rw [add_mul,mul_add,show x+y-(f 2+g 2) = (x-f 2)+(y-g 2) by ring]
  exact (norm_add_le ..).trans (add_le_add p.error q.error)

theorem mul (p : Rounded s A d H x f) (q : Rounded s A e U y g) :
    Rounded s A (d+e) (H*U) (x*y) (fun z => f z*g z) := by
  refine ⟨?_,mul_nonneg p.pos q.pos,?_,?_,?_⟩
  · rw [add_mul,pow_add,mul_mul_mul_comm]
    exact p.digital.mul q.digital
  · rw [norm_mul,pow_add,mul_mul_mul_comm]
    exact mul_le_mul p.before q.before (norm_nonneg _) ((norm_nonneg _).trans p.before)
  · rw [norm_mul,pow_add,mul_mul_mul_comm]
    exact mul_le_mul p.after q.after (norm_nonneg _) ((norm_nonneg _).trans p.after)
  rw [show x*y-f 2*g 2 = (x-f 2)*y+f 2*(y-g 2) by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,Nat.cast_add,pow_add]
  exact (add_le_add
    (mul_le_mul p.error q.before (norm_nonneg _) ((norm_nonneg _).trans p.error))
    (mul_le_mul p.after q.error (norm_nonneg _) ((norm_nonneg _).trans p.after))).trans_eq (by ring)

theorem pow (p : Rounded s A d H x f) (k : ℕ) :
    Rounded s A (k*d) (H^k) (x^k) (fun z => f z ^ k) := by
  induction k with
  | zero => simpa using int s A 1
  | succ k h => simpa only [Nat.succ_mul,pow_succ] using h.mul p

theorem sum {ι : Type} (l : Finset ι) (c : ι → ℝ) (v : ι → ℂ) (t : ι → ℂ → ℂ)
    (p : ∀ i ∈ l, Rounded s A d (c i) (v i) (t i)) :
    Rounded s A d (∑ i ∈ l,c i) (∑ i ∈ l, v i) (fun z => ∑ i ∈ l, t i z) := by
  induction l using Finset.induction_on with
  | empty => exact by simpa using (show Rounded s A d 0 0 (fun _ => 0) from
      ⟨by simpa using Digital.zero (d*s),le_rfl,by simp,by simp,by simp⟩)
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (p i (by simp)).add (ih fun j hj => p j (by simp [hj]))

theorem prod {ι : Type} (l : Finset ι) (k : ι → ℕ) (c : ι → ℝ) (v : ι → ℂ) (t : ι → ℂ → ℂ)
    (p : ∀ i ∈ l, Rounded s A (k i) (c i) (v i) (t i)) :
    Rounded s A (∑ i ∈ l, k i) (∏ i ∈ l, c i) (∏ i ∈ l, v i) (fun z => ∏ i ∈ l, t i z) := by
  induction l using Finset.induction_on with
  | empty => simpa using int s A 1
  | insert i s hi ih =>
    simp only [sum_insert hi,prod_insert hi]
    exact (p i (by simp)).mul (ih fun j hj => p j (by simp [hj]))

end Rounded

namespace Certificate
variable {ι I : Type} {P : (I → ℂ) → ℝ → Prop} {V : I → ℂ}
    {u : ℝ} {c : Certificate P V u ι}

theorem Fits.substitute (p : c.Fits d h M) (hp : 0 ≤ M) (hm : M ≤ 2^s) :
    ∃ w : ℂ → I → ℂ, (∀ z, P (w z) u) ∧
      ∀ i, Rounded s (M+1) d h (V i) (fun z => w z i) := by
  choose a ha using fun j => Rounded.atom hp hm (p.assignment j)
  refine ⟨fun z => c.atPoint (fun j => a j z),fun _ => c.valid _,?_⟩
  intro i
  rw [c.represents i,MvPolynomial.eval₂_eq]
  simp only [atPoint,MvPolynomial.eval₂_eq,Int.coe_castRingHom]
  let k (m : ι →₀ ℕ) : ℝ := ((c.φ i).coeff m).natAbs
  have hk : ∑ m ∈ (c.φ i).support, k m ≤ h := by unfold k;exact_mod_cast p.mass i
  apply Rounded.mono _ (by linarith : 1 ≤ M+1) le_rfl hk
  apply Rounded.sum
  intro m hv
  have deg : ∑ j ∈ m.support, m j ≤ d := (MvPolynomial.le_totalDegree hv).trans (p.degree i)
  apply Rounded.mono _ (by linarith : 1 ≤ M+1) deg le_rfl
  have prod := Rounded.prod m.support (fun j => m j * 1) (fun j => (1:ℝ) ^ m j)
    (fun j => c.z j ^ m j) (fun j z => a j z ^ m j) (fun j _ => (ha j).pow (m j))
  simpa [k] using (Rounded.int s (M+1) ((c.φ i).coeff m)).mul prod

end Certificate
end AtgCheck.Transfer
