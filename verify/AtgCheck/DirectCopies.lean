import AtgCheck.PaperToOrder
import AtgCheck.Modular

/-! Definition 5.1 with a shared tag for the direct sum. The tag tensor is
the one used for direct copies in TensorClassOps.copies. -/
noncomputable section
namespace AtgCheck.Paper
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open Filter
open scoped Classical

lemma height_iff {h : ℕ} {a : ℚ} :
    Height h a ↔ (∃ k ≤ h, a.den = 2^k) ∧ |a| ≤ 2^h := by
  rw [Height, ← Nat.dvd_prime_pow Nat.prime_two]
  constructor
  · rintro ⟨⟨z,hz⟩,habs⟩
    constructor
    · have e : Rat.divInt z ((2^h:ℕ):ℤ) = a := by
        rw [Rat.divInt_eq_div, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, ← hz,
          mul_div_cancel_left₀ _ (by positivity)]
      rw [← Int.natCast_dvd_natCast]
      simpa only [e] using Rat.den_dvd z ((2^h:ℕ):ℤ)
    · rw [abs_mul, abs_of_pos (by positivity : (0:ℚ)<2^h), pow_add] at habs
      exact le_of_mul_le_mul_left habs (by positivity)
  · rintro ⟨⟨d,hd⟩,habs⟩
    constructor
    · refine ⟨a.num * d,?_⟩
      have e : (2:ℚ)^h = a.den * (d:ℚ) := by exact_mod_cast hd
      rw [e,mul_right_comm,Rat.den_mul_eq_num,Int.cast_mul,Int.cast_natCast]
    · rw [abs_mul, abs_of_pos (by positivity : (0:ℚ)<2^h), pow_add]
      exact mul_le_mul_of_nonneg_left habs (by positivity)

variable {S X Y I : Type} [Fintype S] [Fintype X] [Fintype Y] [Fintype I]
  {M : Layout S Y} {L : Layout S X} {H k r : ℕ} {a : Y → ℚ} {u : X → ℚ} {b : ℝ}

abbrev Copies (I : Type) (M : Layout S Y) := (Layout.shared id I).prod M
abbrev copies (I : Type) (v : Y → ℚ) := tmul (shared S I ℚ) v

def Maps.pack (t : I → Maps M L) : Maps (Copies I M) L where
  entry s y x := (t (y.1 s)).entry s y.2 x
  site s y y' x x' hy hx := by
    rw [show y.1 s = y'.1 s from hy.1 s rfl, Maps.site _ _ _ _ _ _ hy.2 hx]

def Maps.slice (t : Maps (Copies I M) L) (i : I) : Maps M L where
  entry s y x := t.entry s (fun _ => i,y) x
  site s _ _ _ _ hy hx := t.site s _ _ _ _ ⟨fun _ _ => rfl,hy⟩ hx

variable [Nonempty S]

omit [Fintype X] in
lemma Maps.run_copies (t : Maps (Copies I M) L) (v : Y → ℚ) (x : X) :
    t.run (copies (S := S) I v) x = ∑ i, (t.slice i).run v x := by
  unfold run
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [copies, tmul_apply, mul_assoc]
  simp_rw [Layout.sum_shared_mul]
  rw [Finset.sum_comm]
  rfl

omit [Fintype X] in
theorem stage_iff :
    Stage L u M a k H b ↔
    ∃ (J : Type) (_ : Fintype J), (Fintype.card J:ℝ) ≤ 2^b ∧
      ∃ t : Maps (Copies J M) L, t.Bounded H ∧
        ∀ x, Near k (u x) (t.run (copies (S := S) J a) x) := by
  constructor
  · rintro ⟨J,_,hc,g,hg,hn⟩
    refine ⟨J,inferInstance,hc,Maps.pack g,fun s y x => hg (y.1 s) s y.2 x,fun x => ?_⟩
    rw [Maps.run_copies]
    exact hn x
  · rintro ⟨J,_,hc,g,hg,hn⟩
    refine ⟨J,inferInstance,hc,g.slice,fun i s y x => hg s (fun _ => i,y) x,fun x => ?_⟩
    rw [← Maps.run_copies]
    exact hn x

/-- No implicit bound is imposed on the coefficients of the spectator
or postcomposition. Only the fixed supply is required to be dyadic. -/
theorem belowMod_iff (hv : ∀ y, Height r (a y)) :
    BelowMod (Raw.of L u).obj (Raw.of M a).obj ↔
      ∀ ε : ℝ, 0 < ε → ∀ c : ℕ, 0 < c → ∃ H : ℕ, ∀ᶠ n : ℕ in atTop,
        ∃ (J : Type) (_ : Fintype J), (Fintype.card J:ℝ) ≤ 2^(ε*n) ∧
          ∃ t : Maps (Copies J (M.pow n)) (L.pow n), t.Bounded (H*n) ∧
            ∀ x, Near (c*n) (tpow u n x) (t.run (copies (S := S) J (tpow a n)) x) := by
  rw [BelowMod, ← compare_iff hv, Compare]
  simp only [stage_iff]

theorem Compare.price (hv : ∀ y, Height r (a y)) (h : Compare L u M a) (p : Price ℚ S) :
    p.ρ (Raw.of L u).obj ≤ p.ρ (Raw.of M a).obj := price_modular p (to_order hv h)

end AtgCheck.Paper
