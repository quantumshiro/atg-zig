import AtgCheck.IslandAdmissible

/-! A common processor size for all descriptors. The local certificate
specifies the public plans, plus their bounds on pins and transfer.
The number of layers is obtained from the lifted sort construction. -/
noncomputable section
namespace AtgCheck.Islands
open Finset
open scoped Classical

open Tag.Cost StageDescent.Series
variable {A n m y B C M K l peak b r R : ℕ} {κ a : ℝ}

structure Charges (A n m y C M K c : ℕ) (a : ℝ) (u : Fin b → ℕ) where
  task : Fin b → Block (h n) c n K
  pins : ∑ i, (task i).F ≤ 2*e A n
  messages : (∑ i, ((task i).W:ℝ)) ≤ M*target (C*(per y m*m)) (e A n) ⌊a*n⌋₊
  extra : (∑ i, ((task i).slack:ℝ)) ≤ 2*y*hp (-a) n
  values : ∀ i, u i = (task i).cap

theorem Charges.admit {u : Fin b → ℕ} {c : ℕ} (s : Charges A n m y C M K c a u)
    (hm : 0<m) (hc : 0<C) (hy : m≤y) (he : e A n ≤ y) (ha : 0≤a) :
    ∑ i, u i ≤ supply A n y (M*C) c K a := by
  simp only [s.values]
  exact all_caps s.task hpos (charge s.task hm hc hy he ha s.pins s.messages s.extra)

def ceiling (A n y M C B d K : ℕ) (a κ : ℝ) :=
  D A a n y * hp κ n * coefficient B (ratio d) (M*C) n K

theorem compile {d : ℕ} (p : Processor) (early : Early A n) (small : r ≤ T n)
    (hk : 0≤κ) (w : 5≤p.b) (narrow : p.b ≤ d*h n)
    (reasonable : p.instructions ≤ V n ^ 3)
    (fits : p.instructions ≤ B * limit (supply A n y (M*C) (ratio d) K a) r) :
    ∃ u, Column.Plan (first A n) (p.height (first A n)) u ∧
      u.layers ≤ 4*(ratio d)^8 ∧
      (r:ℝ) * (p.device (first A n) (word A n κ) u.calls).total p ≤
        ceiling A n y M C B d K a κ := by
  have ok := compatible early hk w narrow reasonable
  obtain ⟨u,plan,lev,bound⟩ := device ok fits (cpu_levels ok (show first A n ≤ 2^n from Nat.sub_le ..))
  refine ⟨u,plan,lev,?_⟩
  have f := (Nat.cast_le (α:=ℝ)).mpr bound
  rw [Nat.cast_mul] at f
  exact f.trans (area early.first_bound.1 small hk)

end AtgCheck.Islands
