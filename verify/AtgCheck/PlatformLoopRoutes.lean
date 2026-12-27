import AtgCheck.PlatformLoopback

/-! A concrete aligned assignment with one diagonal block per worker. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Dispatch.Loopback
open OAI.NumberTheory.Transcendence Tensor TensorRate TensorRate.Copy
open StageDescent StageDescent.Series Budget Finset Balance Messages
open scoped Classical

variable (b : Budget) (n l : ℕ)

theorem diag (align : b.Q n ∣ l) (i j : Fin (T n)) :
    packed (b.Q n) ((table b n l).full Prod.fst (rails b n) (b.Q n)) i j =
    if i = j then l else 0 := by
  rw [packed,matrix]
  by_cases h : i = j
  · rw [if_pos h,pad,Nat.mod_eq_zero_of_dvd align,if_pos rfl,add_zero,
      Nat.mul_div_cancel' align]
  · simp [h,pad]

theorem length (align : b.Q n ∣ l) :
    total (packed (b.Q n) ((table b n l).full Prod.fst (rails b n) (b.Q n))) = T n*l := by
  simp [total,diag b n l align]

theorem route (ok : b.Aligned n) (align : b.Q n ∣ l) (room : T n*l ≤ b.limit n) :
    ∃ x : b.Assignment (table b n l), x.owner = Prod.fst ∧ x.rails = rails b n ∧
      x.length = T n*l := by
  let M := (table b n l).full Prod.fst (rails b n) (b.Q n)
  have sz : total (packed (b.Q n) M) = T n*l := length b n l align
  have fits : total (packed (b.Q n) M) ≤ b.limit n := sz.trans_le room
  have whole : b.Q n ∣ total (packed (b.Q n) M) := by
    rw [sz]
    exact dvd_mul_of_dvd_right align _
  have each (i) : incident (packed (b.Q n) M) i*T n ≤ 2*b.limit n := by
    have h : incident (packed (b.Q n) M) i = l+l := by
      simp [incident,M,diag b n l align,sum_add_distrib]
    rw [h,←two_mul,mul_assoc,mul_comm l]
    exact Nat.mul_le_mul_left _ room
  obtain ⟨p⟩ := place_units M Tpos (b.qpos n) ok.whole.2.2 ok.whole.2.1
    (by rw [b.tape]; omega) fits each
  exact ⟨⟨Prod.fst,rails b n,fair b n l,restored b n l,fits,whole,each,p⟩,rfl,rfl,sz⟩

private theorem filtered {A : Type} {s : Finset A} {p : A → Prop}
    {i : A} (hi : i ∈ @Finset.filter A p (fun a => Classical.propDecidable (p a)) s) :
    p i := (mem_filter.mp hi).2

theorem limit (i : Id b n) (d : Coord b.k) (hl : b.Q n ≤ l) :
    (table b n l).coord (b.Q n) i d ≤ cost n l := by
  have big : l ≤ T n*l := Nat.le_mul_of_pos_left _ Tpos
  have price (a : Id b n) : fee b n l a ≤ cost n l := by unfold fee; split <;> omega
  rcases d with d | (_ | e)
  · rw [Jobs.coord]
    refine le_trans (Nat.mul_le_mul_right (b.Q n) (show _ ≤ 1 from ?_)) ?_
    · apply card_le_one.mpr
      rintro ⟨a,u⟩ ha ⟨a',v⟩ hv
      have eq := (filtered ha).trans (filtered hv).symm
      simpa [table] using eq
    · unfold cost
      omega

  · exact price i
  cases e
  · have h := single_le_sum (f:=fun z => loadAt (table b n l).links z)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [balance,←conserve _ (Prod.fst : Id b n → Fin (T n))] at h
    simp [total,grouped] at h
    rw [Jobs.coord]
    unfold cost
    omega
  · exact price i

end AtgCheck.Feedback.Bridge.Dispatch.Loopback
