import AtgCheck.Modular
import AtgCheck.Hilbert
import OAI.NumberTheory.HeckeWeil.T.Cube.Base
import OAI.NumberTheory.HeckeWeil.Flats.Near

namespace AtgCheck
open OAI.NumberTheory.Transcendence Schanuel TensorPrice Cube TensorRate
open OAI.NumberTheory.HeckeWeil.Flats
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem homogeneous_flat [Laws]
    (planes : ∀ d : ℕ, ∃ p : Price ℚ (EuclideanSpace ℝ (Fin d)), p.d = dist) :
    ∃ p : Price ℚ E, p.d = dist ∧ IsModRates (fun x => p x) ∧ FlatGrid.Homog p := by
  let := Geodesic.geometry (Rat.castHom ℂ)
  obtain ⟨p, h⟩ := FlatGrid.base (inner_flat (E:=E) planes)
  exact ⟨p,h.dist,all_modular p,h.homog⟩

theorem convex_flat [Laws] (p : Price ℚ E) (h : p.d = dist) {S : Type}
    (f g : S → E) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (x : Obj ℚ S) :
    p.pull (fun i => (1 - t) • f i + t • g i) x ≤
      (1 - t) * p.pull f x + t * p.pull g x := by
  let := Geodesic.geometry (Rat.castHom ℂ)
  refine Geodesic.joint p f g _ ht (fun i => ?_) x
  rw [h, ← AffineMap.lineMap_apply_module]
  constructor
  · rw [dist_left_lineMap, Real.norm_of_nonneg ht.1]
  · rw [dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]

theorem near_of_components (z : ℕ) (x y high low : ℚ)
    (eq : x = y + high + low) (hd : ∃ k : ℤ, high = 2^z*k)
    (hl : |low| ≤ (2:ℚ)^(-(z:ℤ))) : Near z x y := by
  obtain ⟨k, rfl⟩ := hd
  refine ⟨k, ?_⟩
  rw [eq, show y + 2^z * (k:ℚ) + low - y - 2^z*k = low by ring]
  exact hl
end AtgCheck
