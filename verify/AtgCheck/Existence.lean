import AtgCheck.Published

/-! Noncomputable consequences of the OpenAI ordinary planar flat theory.
There is no identification of these objects with arbitrary-dimensional
modular spectral functionals. -/
namespace AtgCheck
open OAI.NumberTheory.Transcendence Tensor
open SensorTwo
open scoped Classical
variable {X : Type} [Finite X] [Nonempty X]

theorem attained (L : Layout Plane X) (T : X → ℂ) :
    ∃ v : SensorTwo.FlatTest, ∀ w : SensorTwo.FlatTest, w.ρ L T ≤ v.ρ L T :=
  @Flat.Semantics.maximum flat_semantics X _ _ L T

/-- A single maximizing test works at every threshold for this fixed tensor. -/
noncomputable def maximizingTest (L : Layout Plane X) (T : X → ℂ) :
    SensorTwo.FlatTest := Classical.choose (attained L T)

theorem maximum_criterion (L : Layout Plane X) (T : X → ℂ) (c : ℝ) :
    Flat.FTP L T c ↔ (maximizingTest L T).ρ L T ≤ (2:ℝ)^c := by
  constructor
  · exact fun h => h _
  · exact fun h w => (Classical.choose_spec (attained L T) w).trans h

theorem simultaneous_price :
    ∃ v : SensorTwo.FlatTest, ∀ t : Flat.Target,
        v.ρ t.layout (fun x => t.Y x) = (2:ℝ)^t.cost := by
  obtain ⟨v⟩ := price_exists
  exact ⟨v, fun t => target_price t v⟩

/-- Convert the eventual existence of individual integral separators into
one family chosen for every large degree, with a uniform starting index. -/
theorem separator_family (t : Flat.Target) (hw : Flat.width t.support ≤ 3)
    {B d g θ : ℝ} (hB : 1000 ≤ B) (hI : bits t.Index ≤ B)
    (hg : B⁻¹ ≤ g) (hg' : g ≤ 1)
    (hd : 1 ≤ d) (hd' : d ≤ 100 * B)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2)
    (hrate : 2 * d * θ + 400 * √θ ≤ g / 2) :
    ∃ N : ℕ, ∃ f : (n : ℕ) → (Fin n → t.Index) → ℤ, ∀ n ≥ N,
      (∀ i, |(f n i : ℝ)| ≤ (2 : ℝ) ^ (B^20 * n)) ∧
      Dual.splitDot (f n) 0 t.Y t.Y ≠ 0 ∧
      ∀ a b : t.Index → qbar,
        Dual.Atom (Flat.FTP t.layout) B (t.cost - g) a →
        Dual.Atom (Flat.FTP t.layout) B (t.cost + d) b →
        Dual.PairVanishes (f n) θ a b := by
  have h := @Flat.Laws.multiplicity flat_laws t hw B d g θ hB hI hg hg' hd hd' hθ hθ' hrate
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  refine ⟨N, fun n => if hn : N ≤ n then Classical.choose (hN n hn) else 0, ?_⟩
  intro n hn
  simpa only [dif_pos hn] using Classical.choose_spec (hN n hn)

end AtgCheck
