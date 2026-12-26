import AtgCheck.MassCover
import AtgCheck.WireTemplates
import AtgCheck.SixPoint

/-! Section 10, from a uniform squared-distance inequality to ordinary
rows, a high series and a low series for the same demand. -/
noncomputable section
namespace AtgCheck.Widths
open Finset
open scoped Classical
variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open TensorRate Filter Paper

variable {S : Type} [Fintype S] [Nontrivial S]
  {p : I → ℝ} {q : J → ℝ} {l a b : ℝ} {d : ℕ}

omit [Nontrivial S] [Fintype S] in
lemma fee (r : Price ℚ S) (e : I → Bool → S) (x : I → ℕ) :
    value (decode d x) (fun i => Stamp.distOn r (e i)) = r (Stamp.bundle e x) / d := by
  rw [Stamp.bundle_price,Stamp.tariff,sum_div]
  apply sum_congr rfl
  intro i _
  simp only [decode]
  ring

def MetricBound (p : I → ℝ) (q : J → ℝ) (e : I → Bool → S) (f : J → Bool → S)
    (a : ℝ) : Prop :=
  ∀ r : Price ℚ S, D p (fun i => Stamp.distOn r (e i)) ≤ a*D q (fun j => Stamp.distOn r (f j))

theorem contest (hp : ∀ i, 0<p i) (hq : ∀ j, 0<q j) (ha : 0≤a)
    (hd : 0<d) (hl : 0≤l) (gap : (1+one p/d)*Real.sqrt a ≤ l-one q/d)
    (e : I → Bool → S) (f : J → Bool → S) (m : MetricBound p q e f a)
    {x : I → ℝ} (hx : ∀ i, 0≤x i) (ball : E p x ≤ 1)
    (φ : Point ℚ S) (modular : φ.Modular) :
    ∃ w : net q d l, φ (Stamp.bundle e (up d x)) ≤ φ (Stamp.bundle f w.val) := by
  let r : Price ℚ S := ⟨_,MenuPoint.log_price modular⟩
  obtain ⟨w,hw,h⟩ := cover hp hq ha hd hl gap hx ball (z:=fun j => Stamp.distOn r (f j)) (fun _ => r.d_nonneg ..) (m r)
  rw [fee,fee,div_le_div_iff_of_pos_right (by positivity : (0:ℝ)<d)] at h
  refine ⟨⟨w,hw⟩,?_⟩
  change Real.logb 2 (φ (Stamp.bundle e (up d x))) ≤ Real.logb 2 (φ (Stamp.bundle f w)) at h
  have le := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (φ.pos (Stamp.bundle_ne e (up d x)))).mp h
  rwa [Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num) (φ.pos (Stamp.bundle_ne f w))] at le

def Implements (e : I → Bool → S) (v : I → ℕ) (f : J → Bool → S)
    (net' : Set (J → ℕ)) : Prop :=
  ∃ k M : ℕ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ cL cH : ℕ,
    ∀ᶠ n : ℕ in atTop, ∃ z G low, Templates.Valid ((Stamp.rim e v).pow n) (tpow Stamp.ask n)
      (Set.range fun j : net' => Stamp.bundle f j.val) k n (M*n) (cL*n) (cH*n) (δ*n) z G low

/-- The menu and both selector radii are fixed for all demands. -/
theorem template (hp : ∀ i, 0<p i) (hq : ∀ j, 0<q j) (ha : 0≤a) (hab : a<b)
    (e : I → Bool → S) (f : J → Bool → S) (m : MetricBound p q e f a) :
    ∃ (d : ℕ) (r s : ℚ), 0 < d ∧ 0 < r ∧ r < s ∧ (s:ℝ)^2 < b ∧
    (net q d r).Finite ∧ ∀ x : I → ℝ, (∀ i, 0≤x i) →
       Implements e (up d (normalized p x)) f (net q d r) := by
  obtain ⟨d,hd,r,s,hr,hs,bound,h⟩ := slack p q ha hab
  have fin := finite hq hd r
  let := fin.fintype
  refine ⟨d,r,s,hd,hr,hs,bound,fin,fun x hx => ?_⟩
  obtain ⟨nonneg,ball,_⟩ := normalize hp hx
  exact Templates.bundles (T:=fun _ : net q d r => J) e _ (fun _ => f) (fun w => w.val)
    (contest hp hq ha hd (by exact_mod_cast hr.le) h e f m nonneg ball)

end AtgCheck.Widths
