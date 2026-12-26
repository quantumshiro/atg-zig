import AtgCheck.Comparison
import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Series

/-! Site-local rational maps with an explicit height bound, as in Definition 5.1.
The argument works for any finite nonempty site set. The paper uses it for
at least two sites. -/
noncomputable section
namespace AtgCheck.Paper
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter
open scoped Classical Pointwise

variable {S X Y Z : Type}

/-- Clearing the denominator by 2^h and bounding the cleared numerator by
2^(2h) is equivalent to bounding denominator and magnitude by 2^h. -/
def Height (h : ℕ) (a : ℚ) := Coeff (h+h) (2^h*a)

lemma height_of_frac {h d : ℕ} {a : ℚ} (hd : d ≤ h) (ha : Coeff (d+h) a) :
    Height h (a / 2^d) := by
  have hh : 2^h * (a / 2^d) = 2^(h-d) * a := by
    rw [show (2:ℚ)^h = 2^(h-d) * 2^d by rw [← pow_add, Nat.sub_add_cancel hd],
      mul_assoc, mul_div_cancel₀ _ (by positivity)]
  rw [Height, hh]
  exact ((Stamp.Lattice.pow_coeff _).mul ha).mono (by omega)

lemma height_of_coeff {h : ℕ} {a : ℚ} (ha : Coeff 0 a) : Height h a :=
  ((Stamp.Lattice.pow_coeff _).mul ha).mono (by omega)

structure Maps (M : Layout S Y) (L : Layout S X) where
  entry : S → Y → X → ℚ
  site : ∀ s y y' x x', M.rel s y y' → L.rel s x x' → entry s y x = entry s y' x'

variable {M : Layout S Y} {L : Layout S X} {N : Layout S Z}

namespace Maps
def Bounded (a : Maps M L) (h : ℕ) : Prop := ∀ s y x, Height h (a.entry s y x)
def Signed (a : Maps M L) : Prop := ∀ s y x, Coeff 0 (a.entry s y x)
def Colors (a : Maps M L) (P : Set ℚ) : Prop := ∀ s y x, a.entry s y x ∈ P

def scale (a : Maps M L) (s₀ : S) (c : ℚ) : Maps M L where
  entry s y x := (if s₀ = s then c else 1) * a.entry s y x
  site s y y' x x' hy hx := by rw [a.site s y y' x x' hy hx]

lemma Signed.scale {a : Maps M L} (ha : a.Signed) (s₀ : S) {h : ℕ} {c : ℚ}
    (hc : Height h c) : (a.scale s₀ c).Bounded h := by
  intro s y x
  have h' : Height h (if s₀ = s then c else 1) := by
    split
    · exact hc
    · exact height_of_coeff Coeff.one
  unfold Height at h' ⊢
  simp only [Maps.scale, ← mul_assoc]
  exact (h'.mul (ha s y x)).mono (by omega)

def pull (a : Maps M L) (e : Z → X) (he : N.Local L e) : Maps M N where
  entry s y z := a.entry s y (e z)
  site s y y' _ _ hy hz := a.site s y y' _ _ hy (he s hz)

def filter (a : Maps M L) {P : Set ℚ} (j : S → P) : Maps M L where
  entry s y x := if (j s).val = a.entry s y x then 1 else 0
  site s y y' x x' hy hx := by rw [a.site s y y' x x' hy hx]

lemma signed_filter (a : Maps M L) {P : Set ℚ} (j : S → P) : (a.filter j).Signed := by
  intro s y x
  unfold filter
  dsimp
  split
  · exact Coeff.one
  · exact Coeff.zero

variable [Fintype S] [Fintype Y]
def run (a : Maps M L) (v : Y → ℚ) (x : X) : ℚ :=
  ∑ y, v y * ∏ s, a.entry s y x

lemma scale_run (a : Maps M L) (s₀ : S) (c : ℚ) (v : Y → ℚ) (x : X) :
    (a.scale s₀ c).run v x = c * a.run v x := by
  simp only [run, scale, Finset.prod_mul_distrib, Fintype.prod_ite_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _

lemma res [Finite X] (a : Maps M L) (v : Y → ℚ) :
    (Raw.of M v).obj.Res (Raw.of L (a.run v)).obj := by
  apply Obj.res_obj.mpr
  change M.Res v L (a.run v)
  rw [Layout.res_iff]
  exact ⟨fun z => ∏ s, a.entry s z.1 z.2, ⟨Finset.univ, 1, fun s z => a.entry s z.1 z.2,
    fun s x y h => a.site s _ _ _ _ h.1 h.2, fun _ => (one_mul _).symm⟩, fun _ => rfl⟩

lemma of_res [Finite X] [Nonempty S] {v : Y → ℚ} {u : X → ℚ}
    (h : (Raw.of M v).obj.Res (Raw.of L u).obj) :
    ∃ a : Maps M L, a.run v = u := by
  rw [Obj.res_obj] at h
  change M.Res v L u at h
  rw [Layout.res_iff] at h
  obtain ⟨g, ⟨t,c,f,hf,ef⟩, he⟩ := h
  let a : Maps M L := {
    entry := fun s y x => if s ∈ t then f s (y,x) else 1
    site := by
      intro s y y' x x' hy hx
      split
      · exact hf s _ _ ⟨hy,hx⟩
      · rfl }
  refine ⟨a.scale (Classical.arbitrary S) c, funext fun x => ?_⟩
  rw [scale_run, he, run, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [a, ef, Finset.prod_ite_mem, Finset.univ_inter]
  exact mul_left_comm _ _ _

lemma signed_value {a : Maps M L} (ha : a.Signed) {v : Y → ℚ}
    {p r : ℕ} (hv : ∀ y, Coeff r (v y)) (hy : Fintype.card Y ≤ 2^p) (x : X) :
    Coeff (p+r) (a.run v x) := by
  apply Coeff.sum (m := r)
  · intro y
    exact ((hv y).mul (Coeff.prod_zero (fun s => ha s y x))).mono (by omega)
  rw [Nat.card_eq_fintype_card]
  exact Nat.add_le_add_right ((Nat.clog_le_iff_le_pow (by decide)).mpr hy) _

lemma color_expansion {a : Maps M L} {P : Set ℚ} [Fintype P]
    (ha : a.Colors P) (v : Y → ℚ) (x : X) :
    a.run v x = ∑ j : S → P, (∏ s, (j s).val) * (a.filter j).run v x := by
  unfold run
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  let j₀ (s : S) : P := ⟨_, ha s y x⟩
  rw [Fintype.sum_eq_single j₀]
  · simp [filter, j₀, mul_comm]
  intro j hj
  obtain ⟨s,hs⟩ := Function.ne_iff.mp hj
  have ne : (j s).val ≠ a.entry s y x := fun he => hs (Subtype.ext he)
  have z : (∏ t, (a.filter j).entry t y x) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ s)
    exact if_neg ne
  rw [z, mul_zero, mul_zero]

end Maps

variable [Fintype S] [Fintype X] [Fintype Y]

/-- One power. One independent local map per copy of the supply. -/
def Stage (L : Layout S X) (u : X → ℚ) (M : Layout S Y) (v : Y → ℚ)
    (k H : ℕ) (b : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), (Fintype.card I : ℝ) ≤ 2^b ∧
    ∃ a : I → Maps M L, (∀ i, (a i).Bounded H) ∧
      ∀ x, Near k (u x) (∑ i, (a i).run v x)

/-- The quantifiers of Definition 5.1, on specified bases. -/
def Compare (L : Layout S X) (u : X → ℚ) (M : Layout S Y) (v : Y → ℚ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ c : ℕ, 0 < c → ∃ H : ℕ, ∀ᶠ n : ℕ in atTop,
    Stage (L.pow n) (tpow u n) (M.pow n) (tpow v n) (c*n) (H*n) (ε*n)

end AtgCheck.Paper
