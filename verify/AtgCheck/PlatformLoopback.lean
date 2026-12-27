import AtgCheck.PlatformCharge

/-! Explicitly assign one job per rail interval and one reporting
job per worker. Each report travels to the same worker. No interval
changes owner, and every coordinate of the allocation is balanced. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Dispatch.Loopback
open OAI.NumberTheory.Transcendence Tensor TensorRate TensorRate.Copy
open StageDescent StageDescent.Series Budget Finset Balance Messages
open scoped Classical

variable (b : Budget) (n l : ℕ)

abbrev Id := Fin (T n) × Option (Fin (b.R n))

def cost := 412*(T n*l+2)
def fee (i : Id b n) := if i.2 = none then cost n l else 0

theorem bill (i : Fin (T n)) :
    ∑ z ∈ Relay.set Prod.fst i, fee b n l z = cost n l := by
  rw [sum_eq_single_of_mem (i,none) (by simp [Relay.set])]
  · simp [fee]
  · rintro ⟨a,s⟩ h ne
    have eq : a = i := (mem_filter.mp h).2
    subst a
    cases s with
    | none => contradiction
    | some s => simp [fee]

theorem price : ∑ z, fee b n l z = T n * cost n l := by
  rw [←sum_fiberwise univ Prod.fst]
  have h := bill b n l
  unfold Relay.set at h
  simp only [h,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

def table : b.Table (Id b n) n where
  task _ i := (i.1,some i.2)
  work := fee b n l
  auxiliary := fee b n l
  links i j := if i.2 = none ∧ j = i then l else 0

def rails (_ : Fin b.k) : Relay.Assignment (RailID (T n) (b.R n)) (T n) (b.R n) :=
  Equiv.refl _

theorem original (d : Fin b.k) :
    (table b n l).old Prod.fst d = Relay.after (rails b n d) := rfl

theorem restored : (table b n l).assigned Prod.fst (rails b n) := by
  intro d i
  rw [original]
  exact ⟨Relay.exact _ _,by simp [Relay.moved,Relay.exact]⟩

theorem grouped (i j : Fin (T n)) :
    group (table b n l).links Prod.fst i j = if i = j then l else 0 := by
  unfold group
  rw [sum_eq_single_of_mem (i,none) (by simp [Relay.set])]
  · simp [table,Relay.set]
  · rintro ⟨a,s⟩ h ne
    have eq : a = i := (mem_filter.mp h).2
    subst a
    cases s with
    | none => contradiction
    | some s => simp [table]

theorem matrix (i j : Fin (T n)) :
    (table b n l).full Prod.fst (rails b n) (b.Q n) i j = if i = j then l else 0 := by
  simp [Jobs.full,original,grouped,Relay.send]
  intro d
  right
  apply eq_empty_iff_forall_notMem.mpr
  intro k h
  obtain ⟨yes,no⟩ := (@Finset.mem_sdiff _ (fun a b => Classical.propDecidable (a = b)) _ _ _).mp (mem_filter.mp h).1
  exact no yes

theorem equal (d : Coord b.k) : ∃ w : ℕ, ∀ i : Fin (T n),
    ∑ z ∈ Relay.set (Prod.fst : Id b n → Fin (T n)) i,
      (table b n l).coord (b.Q n) z d = w := by
  rcases d with d | (_ | a)
  · exact ⟨b.R n * b.Q n,fun i => by rw [Jobs.count,original,Relay.exact]⟩
  · exact ⟨cost n l,bill b n l⟩
  cases a
  · refine ⟨l+l,fun i => ?_⟩
    simp only [Jobs.coord,←coalesce,incident,grouped,sum_add_distrib]
    simp
  · exact ⟨cost n l,bill b n l⟩

theorem fair : (table b n l).Even Prod.fst (b.Q n) b.ρ (power J 0.7 n) := by
  intro i d
  obtain ⟨w,hw⟩ := equal b n l d
  have total : (∑ z, (table b n l).coord (b.Q n) z d) = T n*w := by
    rw [←sum_fiberwise univ Prod.fst]
    unfold Relay.set at hw
    simp only [hw,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [mean,←Nat.cast_sum,←Nat.cast_sum,hw,total,Nat.cast_mul,
    mul_div_cancel_left₀ _ (Nat.cast_pos.mpr Tpos).ne',sub_self,abs_zero]
  exact add_nonneg (mul_nonneg b.rho_pos.le (Nat.cast_nonneg _)) power.pos.le

end AtgCheck.Feedback.Bridge.Dispatch.Loopback
