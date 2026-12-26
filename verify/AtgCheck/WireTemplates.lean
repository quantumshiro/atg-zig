import AtgCheck.TemplateWindow
import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Bundle

/-! Lemma 5.10. In fact the alternatives can have any fixed finite
formats with entries in {0, ±1}. The constants are explicit. -/
noncomputable section
namespace AtgCheck.Templates
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open TensorRate Paper Filter
open scoped Classical
variable {S X : Type} [Fintype S] {A : Set (Obj ℚ S)} {L : Layout S X}
  {g : X → ℚ} {q n d H M p : ℕ} {b : ℝ}

def Ordinary (L : Layout S X) (A : Set (Obj ℚ S)) (q n d H : ℕ) (b : ℝ)
    (z : X → ℚ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (w : J → X → ℚ) (l : J → ℤ),
    (Fintype.card J : ℝ) ≤ 2^b ∧ (∀ j, Row A q n L (w j)) ∧
    (∀ j, -(d:ℤ) ≤ l j ∧ l j < H) ∧ ∀ x, z x = ∑ j, 2^l j*w j x

structure Valid (L : Layout S X) (g : X → ℚ) (A : Set (Obj ℚ S)) (q n M low high : ℕ)
    (b : ℝ) (z G l : X → ℚ) : Prop where
  exact_sum (x) : g x = z x + G x + l x
  ordinary : Ordinary L A q n (low+M) high b z
  high_digits : Series L high (↑high+M) M G
  low_digits : Series L (-↑(low+M)) (-↑low) M l
  high_ent (x) : Ent high (G x)
  low_bound (x) : |l x| ≤ (2:ℚ)^(-(low:ℤ))

variable [Fintype X] [Nonempty S]

theorem construct {low : ℕ} (hx : Fintype.card X ≤ 2^p) (hg : ∀ x, Coeff 0 (g x))
    (t : Test L g A q n (low+M+H) (b/2)) (bits : 3*p+q*n+3 ≤ M)
    (hb : b/2 ≤ p) (cost : (↑(low+M+H) : ℝ) ≤ 2^(b/2))
    (cap : Fintype.card X * (M+1) ≤ 2^M) :
    ∃ z G l, Valid L g A q n M low H b z G l := by
  obtain ⟨J,_,w,c,s,t⟩ := t
  have hi : Fintype.card J ≤ 2^p := by
    have k := c.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hb)
    rw [Real.rpow_natCast] at k
    exact_mod_cast k
  let d := low+M
  obtain ⟨l,G,f,hl,hG,hf,e⟩ := window (d := d) hx hi hg (fun i => (s i).bound) t bits
    (by unfold d; omega) (by unfold d; omega)
  let Z (x) := (2:ℚ)^(-(d:ℤ)) * ∑ i, ∑ j, (2:ℚ)^j.val * (f i j * w i x)
  refine ⟨Z,fun x => 2^(H:ℤ)*G x,fun x => 2^(-(d:ℤ))*l x,?_⟩
  constructor
  · intro x
    have eq := e x
    rw [pow_add] at eq
    apply mul_left_cancel₀ (by positivity : (2:ℚ)^d ≠ 0)
    unfold Z
    rw [zpow_natCast,zpow_neg,zpow_natCast,mul_add,mul_add,
      mul_inv_cancel_left₀ (by positivity),mul_inv_cancel_left₀ (by positivity),← eq]
    rw [← mul_assoc]
    dsimp only [d]
    have swap (a b c : ℚ) : a+b+c = c+b+a := by abel
    exact swap _ _ _
  · refine ⟨J × Fin (low+M+H),inferInstance,fun j x => f j.1 j.2 * w j.1 x,
      fun j => (j.2.val:ℤ)-d,?_,fun j => (s j.1).sign (hf j.1 j.2),fun j => ?_,fun x => ?_⟩
    · rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
      exact (mul_le_mul c cost (by positivity) (by positivity)).trans (by
        rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2),add_halves])
    · have k := j.2.isLt
      dsimp [d]
      omega
    · unfold Z
      rw [Fintype.sum_prod_type]
      simp only [Finset.mul_sum,sub_eq_add_neg,add_comm _ (-(d:ℤ)),
        zpow_add₀ (by norm_num : (2:ℚ) ≠ 0),zpow_natCast,mul_assoc]
  · exact series L _ cap hG
  · have a := series L (-(d:ℤ)) cap hl
    rw [show -(d:ℤ)+M = -(low:ℤ) by unfold d; omega] at a
    exact a
  · intro x
    obtain ⟨y,e⟩ := (hG x).whole
    exact ⟨y,by rw [e]⟩
  · exact fun x => Stamp.abs_scaled (by unfold d; omega) (hl x)

def margin (p q : ℕ) : ℕ := 3*p+q+6

lemma digits_cost (k : ℕ) {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (↑(k*n):ℝ) ≤ 2^(δ*n) := by
  filter_upwards [poly_cost 2 pos,eventually_ge_atTop k] with n b h
  refine le_trans ?_ b
  have h' : k*n ≤ (n+1)^2 := by nlinarith
  exact_mod_cast h'

lemma correction_cost (q : ℕ) (hx : Fintype.card X ≤ 2^p) :
    ∀ᶠ n : ℕ in atTop,
      Fintype.card (Fin n → X) * (margin p q * n + 1) ≤ 2^(margin p q * n) := by
  filter_upwards [Stamp.grow (margin p q + 1) 1] with n h
  have c : margin p q * n + 1 ≤ 2^n := by rw [pow_one] at h; nlinarith
  refine (Nat.mul_le_mul (power_card hx n) c).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold margin
  nlinarith

omit [Nonempty S] in
theorem wire [Nontrivial S] (hx : Fintype.card X ≤ 2^p)
    (hg : ∀ x, Coeff 0 (g x)) (nz : (Raw.of L g).obj ≠ 0)
    (finite : A.Finite) (offered : Offered A q)
    (spectral : ∀ φ : Point ℚ S, φ.Modular → ∃ y ∈ A, φ (Raw.of L g).obj ≤ φ y)
    {δ : ℝ} (pos : 0 < δ) (small : δ ≤ 1) (cL cH : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ z G l, Valid (L.pow n) (tpow g n) A q n (margin p q*n)
      (cL*n) (cH*n) (δ*n) z G l := by
  let k := cL + margin p q + cH
  have approx := tests offered (menu nz finite spectral) k (half_pos pos)
  filter_upwards [approx,digits_cost k (half_pos pos),correction_cost q hx,
    eventually_ge_atTop 1] with n t cost cap posn
  have bound : Fintype.card (Fin n → X) ≤ 2^((p+1)*n) :=
    (power_card hx n).trans (Nat.pow_le_pow_right (by decide) (by nlinarith))
  have expr : k*n = cL*n+margin p q*n+cH*n := by unfold k; ring
  rw [expr,show δ/2*n = δ*n/2 by ring] at t cost
  apply construct bound (fun x => by simpa using power_coeff hg n x) t _ _ cost cap
  · unfold margin
    nlinarith
  · push_cast
    have hn : 0 < (n:ℝ) := by exact_mod_cast posn
    nlinarith


omit [Nonempty S] in
/-- Specialization to a demand and a finite list of products of binary
wires. Repetitions are encoded by the width of each wire. -/
theorem bundles [Nontrivial S] {D J : Type} [Fintype D] [Fintype J]
    {T : J → Type} [∀ j, Fintype (T j)]
    (e : D → Bool → S) (v : D → ℕ)
    (a : ∀ j, T j → Bool → S) (w : ∀ j, T j → ℕ)
    (spectral : ∀ φ : Point ℚ S, φ.Modular → ∃ j, φ (Stamp.bundle e v) ≤ φ (Stamp.bundle (a j) (w j))) :
    ∃ q M : ℕ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ cL cH : ℕ,
      ∀ᶠ n : ℕ in atTop, ∃ z G l, Valid ((Stamp.rim e v).pow n) (tpow Stamp.ask n)
        (Set.range fun j => Stamp.bundle (a j) (w j)) q n (M*n)
        (cL*n) (cH*n) (δ*n) z G l := by
  let q := Finset.univ.sup (fun j => 2 * Stamp.qty (w j))
  refine ⟨q,margin (2*Stamp.qty v) q,fun δ pos small cL cH =>
    wire (Stamp.pins_card v).le Stamp.rs_coeff ?_ (Set.finite_range _) ?_ ?_ pos small cL cH⟩
  · change (Stamp.kit e v).obj ≠ 0
    rw [Stamp.kit_obj]
    exact Stamp.bundle_ne e v
  · rintro _ ⟨j,rfl⟩
    refine ⟨Stamp.Pins (w j), inferInstance,Stamp.rim (a j) (w j),Stamp.ask,
      Stamp.kit_obj (a j) (w j),?_,Stamp.rs_coeff⟩
    rw [Stamp.pins_card]
    exact Nat.pow_le_pow_right (by decide) (Finset.le_sup (f := fun i => 2 * Stamp.qty (w i))
      (Finset.mem_univ j))
  · intro φ m
    obtain ⟨j,hj⟩ := spectral φ m
    refine ⟨_,⟨j,rfl⟩,?_⟩
    change φ (Stamp.kit e v).obj ≤ _
    rwa [Stamp.kit_obj]

end AtgCheck.Templates
