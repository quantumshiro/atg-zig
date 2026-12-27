import AtgCheck.FusionAddress

/-! Selector digits can be fixed on an absorbed edge when all orders
with the specified histogram coincide. This includes corrections. -/
noncomputable section
namespace AtgCheck.Fusion
open Motif Motif.Select Finset
open scoped Classical
variable {I W : Type} [Fintype I]

lemma active_order (code : I ↪ W) (z : Fin 8 → W) (s : Site) (r : I → ℤ)
    (h : localValue code z s r ≠ 0) : ∃ i, accepts code z s i := by
  by_contra! bad
  simp [localValue,raw,bad] at h

lemma fixed_order {K : Type} [DecidableEq K] {r : ℕ} (m : K → ℕ) (k : K)
    (only : ∀ j, j ≠ k → m j = 0) : Subsingleton (Orders r m) := by
  have single (w : Orders r m) (i : Fin r) : w.val i = k := by
    by_contra h
    have p := only _ h
    have z : Histogram.counts w.val (w.val i) = 0 := by rw [w.property,p]
    have t : 0 < Histogram.counts w.val (w.val i) := card_pos.mpr
      ⟨i,mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    omega
  exact ⟨fun x y => Subtype.ext (funext fun i => (single x i).trans (single y i).symm)⟩

variable (c : I → Cell) (old : End c → End c → ℤ) (h : Choice c)
abbrev Ordering (i : I) := Orders (c i).copies (h i).val

theorem prescribed (x : Arguments c h) (v : value c old h x ≠ 0) (i : I) (e : Fin 8)
    (order : Ordering c h i) (unique : Subsingleton (Ordering c h i)) :
    (x.2 i).2 e = codes (h i).val (c i).code (c i).copies order := by
  have survives : (c i).entry (x.1.1 i) (x.1.2 i) (h i) (x.2 i) (offer e false) ≠ 0 := by
    intro eq
    apply v
    unfold value
    rw [prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ (offer e false)) eq),mul_zero]
  obtain ⟨w,hw⟩ := active_order _ _ _ _ survives
  rw [← unique.elim w order]
  exact hw e false rfl

end AtgCheck.Fusion
