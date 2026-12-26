import AtgCheck.ModOrder
import AtgCheck.DirectCopies
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Mask

/-! All fields of OpenAI's TensorRate.ModularLaws, including field
reflection, extension and the finite and infinite site conditions. -/
noncomputable section
namespace AtgCheck.MenuPoint
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open scoped Classical Pointwise
variable {K F S T : Type} [Field K] [Field F]

lemma respect_map (f : S → T) {x y : Obj K S} (h : BelowMod x y) :
    BelowMod (Obj.map f x) (Obj.map f y) := by
  have h' := (show AsymptoticOrder {x} {y} from h).map f
  rw [Set.image_singleton, Set.image_singleton] at h'
  exact h'

lemma reflect_map [Nonempty S] (f : S → T) {x y : Obj K S} (hf : Function.Injective f)
    (h : BelowMod (Obj.map f x) (Obj.map f y)) : BelowMod x y := by
  obtain ⟨g,hg⟩ := hf.hasLeftInverse
  have h' := respect_map g h
  rw [Obj.map_map, Obj.map_map, hg.id, Obj.map_id, Obj.map_id] at h'
  exact h'

lemma reflect [Finite S] [Nonempty S] (σ : K →+* F) (x y : Obj K S)
    (h : BelowMod (Obj.base σ x) (Obj.base σ y)) : BelowMod x y := by
  by_cases hy : y = 0
  · rw [hy,map_zero] at h
    have hx := (Obj.base_eq_zero σ _).mp (below_zero h)
    rw [hx]
    exact restrict (.zero _)
  apply AsymptoticOrder.unbase σ _ (Live.singleton hy)
  rw [Set.image_singleton,Set.image_singleton]
  exact h

lemma extend [Finite S] [Nontrivial S] (σ : K →+* F) (φ : Point K S) (m : φ.Modular) :
    ∃ ψ : Point F S, ψ.Modular ∧ ∀ x, ψ (Obj.base σ x) = φ x := by
  obtain ⟨p,w,eq⟩ := (normalized φ).mp m
  obtain ⟨q,hq⟩ := extend_field σ p
  have wq : q.width id = 1 := by
    rw [← w, Price.width, Price.width, ← hq, ← Raw.base_obj, Raw.base_label]
  refine ⟨⟨q.ρ,Full.isPoint q wq⟩,fun _ _ h => price_modular q h,fun x => ?_⟩
  change q.ρ _ = _
  rw [← eq]
  by_cases hx : x = 0
  · rw [hx,map_zero,Price.ρ_zero,Price.ρ_zero]
  rw [q.ρ_of (by simpa using hx), p.ρ_of hx,hq]

lemma closed (K S : Type) [Field K] : IsClosed {φ : Point K S | φ.Modular} := by
  have eq : {φ : Point K S | φ.Modular} =
      ⋂ x, ⋂ y, ⋂ (_ : BelowMod x y), {φ : Point K S | φ x ≤ φ y} := by
    ext
    simp [Point.Modular]
  rw [eq]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro y
  apply isClosed_iInter
  intro _
  have ev (a : Obj K S) : Continuous (fun φ : Point K S => φ a) := by
    change Continuous (fun φ : {f : Obj K S → ℝ // IsPoint f} => φ.val a)
    exact (continuous_apply a).comp continuous_subtype_val
  exact isClosed_le (ev x) (ev y)

/-- The modular semiring preorder, spectral separation and extension laws.
Kept as a theorem so imports do not install global type class instances. -/
theorem laws : ModularLaws where
  order _ _ _ _ _ _ ops := ⟨rel,rel_iff,fun _ _ => le_rfl,
    fun _ _ _ h g p => (h p).trans (g p),rel_add ops,rel_mul ops,fun _ => rel_nat ops⟩
  res := restrict
  map f _ _ := ⟨respect_map f,reflect_map f⟩
  comparison := comparison
  reflect := reflect
  extend := extend
  closed K S _ _ _ := closed K S
  normalized := normalized
  system := system
  finite := finite

/-- The common test of Proposition 5.3 in the explicit dyadic convention. -/
theorem paper_spectral {X Y : Type} [Fintype S] [Nontrivial S] [Fintype X] [Fintype Y]
    {L : Layout S X} {M : Layout S Y} {u : X → ℚ} {v : Y → ℚ} {r : ℕ}
    (hv : ∀ y, Paper.Height r (v y)) :
    Paper.Compare L u M v ↔ ∀ φ : Point ℚ S, φ.Modular →
      φ (Raw.of L u).obj ≤ φ (Raw.of M v).obj :=
  (Paper.compare_iff hv).trans (comparison _ _)

end AtgCheck.MenuPoint
