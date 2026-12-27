import AtgCheck.PlatformLoopBounds

/-! A selected assignment with actual command and work charges.
Compare its equal per-worker bills with the heaviest worker of a
feasible assignment supplied by the allocation theorem. -/
noncomputable section
namespace AtgCheck.Feedback.Bridge.Dispatch.Loopback
open OAI.NumberTheory.Transcendence Tensor TensorRate TensorRate.Copy
open StageDescent StageDescent.Series Budget Finset Balance Messages Filter
open scoped Classical

variable {b : Budget} {D : ℕ → ℕ} {n l : ℕ}
@[instance_reducible] def order (b : Budget) (n : ℕ) : LinearOrder (Id b n) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective

theorem fits (h : Window b n) (c : b.Caps (table b n l))
    (x : b.Assignment (table b n l)) (own : x.owner = Prod.fst) : x.Fits 12 := by
  let : LinearOrder (Id b n) := order b n
  obtain ⟨y,hy⟩ := h.allocation _ _ c
  have big : ∃ i, cost n l ≤ ∑ z ∈ Relay.set y.owner i, fee b n l z := by
    by_contra! bad
    have lt := sum_lt_sum_of_nonempty (univ_nonempty (α:=Fin (T n))) (fun i _ => bad i)
    unfold Relay.set at lt
    rw [sum_fiberwise,price,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at lt
    exact lt_irrefl _ lt
  obtain ⟨i,hi⟩ := big
  have rhs := hy i
  intro j
  simp only [table,own,bill] at rhs ⊢
  exact ⟨(add_le_add_left (add_le_add_left (Nat.cast_le.mpr hi) _) _).trans rhs.1,
    (add_le_add_left (add_le_add_left (Nat.cast_le.mpr hi) _) _).trans rhs.2⟩

structure Plan (b : Budget) (D : ℕ → ℕ) (n : ℕ) where
  win : Window b n
  adm : b.Admits n
  header : Menu.width n (4*h n+2) ≤ b.D n
  caps : b.Caps (table b n (Socket.span b D n))
  assignment : b.Assignment (table b n (Socket.span b D n))
  own : assignment.owner = Prod.fst
  placed : assignment.rails = rails b n
  size : assignment.length = T n * Socket.span b D n

theorem generated (b : Budget) (slow : Slow J (fun n => D n)) :
    ∀ᶠ n in atTop, Nonempty (Plan b D n) := by
  filter_upwards [Dispatch.eventual b,b.admits,Menu.room b Budget.exponent_bits,caps b slow]
    with n h a header cap
  have traffic := cap.traffic
  rw [←conserve _ (Prod.fst : Id b n → Fin (T n))] at traffic
  simp [total,grouped] at traffic
  have room : T n * Socket.span b D n ≤ b.limit n := by omega
  obtain ⟨x,own,placed,size⟩ := route b n _ h.alignment (Socket.block b D n) room
  exact ⟨⟨h,a,header,cap,x,own,placed,size⟩⟩

namespace Plan
variable (p : Plan b D n) {F : Type} {frame : Bundle F}
  {u : Board frame (b.controller n) ((h n)^2) (T n)}

def load (u : Board frame (b.controller n) ((h n)^2) (T n))
    (jobs : Fin (T n) → List (Link.Op u.pins))
    (pay : ∀ i, 412*(jobs i).length ≤ cost n (Socket.span b D n)) : Load u where
  Id := Id b n
  order := order b n
  jobs := table b n (Socket.span b D n)
  caps := p.caps
  perm _ := Equiv.refl _
  stays _ _ _ _ h := h
  ops x := if x.owner = Prod.fst then jobs else fun _ => []
  header x i := by
    split
    next e =>
      rw [e]
      refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (div_nonneg
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hp_pos.le))
      change _ ≤ ((∑ z ∈ Relay.set Prod.fst i, fee b n (Socket.span b D n) z : ℕ):ℝ)
      rw [bill]
      exact_mod_cast pay i
    next =>
      simp only [List.length_nil,Nat.cast_zero,mul_zero]
      exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg (div_nonneg (Nat.cast_nonneg _)
        (Nat.cast_nonneg _)) hp_pos.le)
  work x i := by
    split
    next e =>
      rw [e]
      refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hp_pos.le))
      change _ ≤ ((∑ z ∈ Relay.set Prod.fst i, fee b n (Socket.span b D n) z : ℕ):ℝ)
      rw [bill]
      exact_mod_cast pay i
    next =>
      simp only [List.length_nil,Nat.cast_zero,mul_zero]
      exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hp_pos.le)

end Plan
end AtgCheck.Feedback.Bridge.Dispatch.Loopback
