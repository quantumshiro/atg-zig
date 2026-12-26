import OAI.NumberTheory.Transcendence.TensorRate.FullWidth
import OAI.NumberTheory.Transcendence.TensorRate.Modular
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Composition

namespace AtgCheck
open OAI.NumberTheory.Transcendence Schanuel TensorPrice TensorRate
open scoped Classical Pointwise
open Filter

variable {K S : Type} [Field K]

theorem zero_packet {A : Alpha K S} (ha : A ⊆ Packets {0}) {n : ℕ} (hn : 0 < n)
    {w : Obj K S} (hw : w ∈ Words A n) : w = 0 := by
  obtain ⟨I, fi, l, f, pos, mem, size, rfl⟩ := hw
  have : Nonempty I := by
    by_contra! hempty
    simp at size
    omega
  obtain ⟨i⟩ := this
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  by_contra ne
  obtain ⟨v, hv, res⟩ := ha (mem i)
  have nz : v ≠ 0 := res.ne ne
  change v ∈ ({0} : Set (Obj K S)) ^ l i at hv
  rw [Set.singleton_pow, zero_pow (pos i).ne'] at hv
  exact nz hv

theorem below_zero [Finite S] [Nonempty S] {x : Obj K S} (h : BelowMod x 0) : x = 0 := by
  change AsymptoticOrder {x} {0} at h
  have buy := h.buy (Set.mem_singleton x)
  obtain ⟨A, _, ha, ev⟩ := buy 0 1 (by norm_num)
  obtain ⟨n, test, hn⟩ := (ev.and (eventually_gt_atTop 0)).exists
  rw [zero_mul] at test
  obtain ⟨r, hr⟩ := (x^n).exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨W, _, mem, annihilate⟩ := test.tests r hr
  by_contra hx
  obtain ⟨i, hi⟩ := Raw.exists_ne (show r.obj ≠ 0 by rw [hr]; exact pow_ne_zero _ hx)
  have e := annihilate (fun j => if j = i then 1 else 0) (by
    intro j
    split
    · exact ShortEntry.one
    · exact ShortEntry.zero _) (by
      intro w hw
      have eq : w = 0 := Raw.obj_zero.mp (zero_packet ha hn (mem w hw))
      simp [eq])
  exact hi (by simpa using e)

theorem price_modular [Finite S] [Nonempty S] (p : Price K S) {x y : Obj K S}
    (h : BelowMod x y) : p.ρ x ≤ p.ρ y := by
  by_cases hy : y = 0
  · subst y
    rw [below_zero h]
  by_cases hx : x = 0
  · rw [hx, p.ρ_zero]
    exact p.nonneg_ρ y
  obtain ⟨_,rfl,b⟩ := p.tx (Set.finite_singleton _) ⟨_,rfl,hy⟩ h
  rw [p.ρ_of hx, p.ρ_of hy]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) b

theorem finite_modular [Finite S] (p : Price K S) : ModScale (fun x => p x) := by
  cases isEmpty_or_nonempty S
  · exact Or.inl p.empty_sites
  rcases (p.width_nonneg id).eq_or_lt with hw | hw
  · exact Or.inl (Full.collapsed p hw.symm)
  · refine Or.inr ⟨⟨_,Full.isPoint _ (Full.norm_width p hw)⟩, ?_,_,hw, fun x => ?_⟩
    · exact fun _ _ h => price_modular _ h
    · rw [show Real.logb 2 _ = Full.normalized p hw x from Full.log _ x, Full.norm_un]

theorem all_modular (p : Price K S) : IsModRates (fun x => p x) :=
  fun s => finite_modular (p.pull (Subtype.val : s → S))
end AtgCheck
