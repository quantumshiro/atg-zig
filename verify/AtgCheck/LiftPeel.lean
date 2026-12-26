import AtgCheck.LiftLattice

/-! Denominator descent by annihilation. Expanding N as Z minus U
leaves fractions with bounded denominators and terms containing a
large group of U factors. After writing the remaining Z as U plus N,
the latter terms vanish by induction. -/
noncomputable section
namespace AtgCheck.Lift
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open Filter Paper
open scoped Classical Pointwise

variable {X B : Type} [Fintype X] [Fintype B]
  {U N Z P T : X → ℚ} {D h l b p q H k r d : ℕ} {s t : Finset B}
  {f E : (B → X) → ℚ}

omit [Fintype B] [Fintype X] in
lemma split (e : ∀ x, Z x = U x + N x) (t : Finset B) (x : B → X) :
    (∏ i ∈ t, Z (x i)) = ∑ j ∈ t.powerset,
      (∏ i ∈ j, U (x i)) * ∏ i ∈ t \ j, N (x i) := by
  simp only [e,Finset.prod_add]

lemma peel (hz : ∀ x, Whole (Z x)) (e : ∀ x, Z x = U x + N x)
    (hu : ∀ x, Clears D h (U x)) (hf : ∀ x, Whole (f x))
    (large : ∀ j ⊆ t, b < h*j.card →
      ∑ x, f x * ((∏ i ∈ j, U (x i)) * ∏ i ∈ t \ j, N (x i)) = 0) :
    Clears D b (∑ x, f x * ∏ i ∈ t, N (x i)) := by
  have en (x : X) : N x = -U x + Z x := by rw [e]; ring
  simp only [split en t, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Clears.sum
  intro j hj
  have sub := Finset.mem_powerset.mp hj
  by_cases lo : h*j.card ≤ b
  · apply Clears.sum
    intro x _
    apply Clears.mul_left (hf x)
    apply Clears.mul_right _ (Whole.prod _ fun i _ => hz _)
    apply Clears.mono _ lo
    apply Clears.prod
    intro i _
    unfold Clears
    rw [mul_neg]
    exact Whole.neg (hu _)
  simp only [Finset.prod_neg,split e (t \ j),Finset.mul_sum]
  rw [Finset.sum_comm]
  have zero : ∀ a ∈ (t \ j).powerset,
      ∑ x, f x * (((-1:ℚ)^j.card * ∏ i ∈ j, U (x i)) *
        ((∏ i ∈ a, U (x i)) * ∏ i ∈ (t \ j) \ a, N (x i))) = 0 := by
    intro a ha
    have suba := Finset.mem_powerset.mp ha
    have dis : Disjoint j a := Finset.disjoint_sdiff.mono_right suba
    have sm : j ∪ a ⊆ t := Finset.union_subset sub (suba.trans Finset.sdiff_subset)
    have high := large (j ∪ a) sm ((lt_of_not_ge lo).trans_le
      (Nat.mul_le_mul_left _ (Finset.card_le_card Finset.subset_union_left)))
    have diff : t \ (j ∪ a) = (t \ j) \ a := by ext; simp; tauto
    rw [diff] at high
    simp only [Finset.prod_union dis] at high
    calc
      _ = (-1:ℚ)^j.card * ∑ x, f x *
          (((∏ i ∈ j, U (x i)) * ∏ i ∈ a, U (x i)) * ∏ i ∈ (t \ j) \ a, N (x i)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [high,mul_zero]
  rw [Finset.sum_eq_zero zero]
  exact Whole.clears ⟨0,by simp⟩

structure Fixed (s t : Finset B) (E : (B → X) → ℚ) (d : ℕ) : Prop where
  subset : t ⊆ s
  few : 2*s.card ≤ 2*t.card + d
  digit : ∀ x, Coeff 0 (E x)
  depends : ∀ x y, (∀ i ∈ s \ t, x i = y i) → E x = E y

omit [Fintype B] [Fintype X] in
lemma Fixed.remove {j : Finset B} (a : Fixed s t E d) (hj : j ⊆ t) :
    Fixed (s \ j) (t \ j) E d where
  subset := Finset.sdiff_subset_sdiff a.subset Finset.Subset.rfl
  few := by
    have := a.few
    have := Finset.card_sdiff_add_card_eq_card hj
    have := Finset.card_sdiff_add_card_eq_card (hj.trans a.subset)
    omega
  digit := a.digit
  depends := by
    intro x y hxy
    apply a.depends
    intro i hi
    obtain ⟨hs,ht⟩ := Finset.mem_sdiff.mp hi
    exact hxy i (Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hs,fun e => ht (hj e)⟩,fun e => ht (Finset.mem_sdiff.mp e).1⟩)


variable {S F : Type} [Field F] [CharZero F] {L : Layout S X} {v : Obj ℚ S} {C a : ℕ}
  {A : Family L (fun x => (U x : F)) v q C a}

lemma Fixed.short (w : Fixed s t E d) (hs : s.card ≤ d) (kill : Kills f (A.bank d s k))
    (N : X → ℚ) : ∑ x, f x * E x * ∏ i ∈ t, N (x i) = 0 := by
  simp only [mul_assoc]
  apply kill.short_rat hs
  intro x y e
  rw [w.depends x y (fun i hi => e i (Finset.mem_sdiff.mp hi).1)]
  exact congrArg (E y * ·) (Finset.prod_congr rfl fun i hi => congrArg N (e i (w.subset hi)))

lemma process (A : Family L (fun x => (U x : F)) v q C a) {j : Finset B}
    (h : ∀ w ∈ A.group j, ∑ x, (f*w) x * E x * ∏ i ∈ t, N (x i) = 0) :
    ∑ x, f x * E x * ((∏ i ∈ j, U (x i)) * ∏ i ∈ t, N (x i)) = 0 := by
  have a := A.span_rat j (fun x => f x * E x * ∏ i ∈ t, N (x i)) (by
    intro w hw
    simpa only [Pi.mul_apply,mul_assoc,mul_left_comm,mul_comm] using h w hw)
  simpa only [mul_assoc,mul_left_comm,mul_comm] using a

/-- The induction spends one group only when more than b digits
of denominator have been exposed. The invariant uses h times the
number of remaining positions, so h = 0 requires no special case. -/
theorem descend (hD : 2 ≤ D) (hx : Fintype.card X ≤ 2^p)
    (hz : ∀ x, Whole (Z x)) (e : ∀ x, Z x = U x + N x)
    (hu : ∀ x, Clears D h (U x)) (hn : ∀ x, |(D:ℚ)^l * N x| ≤ 1)
    (fast : ∀ m : ℕ, d < 2*m → b + (p*Fintype.card B + H) < l*m)
    (w : Fixed s t E d) (hf : ∀ x, Coeff r (f x))
    (cost : r + q*s.card ≤ H) (quota : h*t.card ≤ b*k)
    (kill : Kills f (A.bank d s k)) :
    ∑ x, f x * E x * ∏ i ∈ t, N (x i) = 0 := by
  induction k using Nat.strong_induction_on generalizing s t r f with
  | h k ih =>
    by_cases hs : s.card ≤ d
    · exact w.short hs kill N
    have pos : d < 2*t.card := by have := w.few; omega
    refine clear_sum hD hx hn (H := H) (fun x => ((hf x).mono (by omega : r ≤ H)).bound)
      (fun x => by simpa using (w.digit x).bound) (fast _ pos) ?_
    refine peel (f := fun x => f x * E x) hz e hu
      (fun x => ((hf x).mul (w.digit x)).whole) ?_
    intro j hj high
    apply process (f := f) (E := E) A
    intro y hy
    have eq := congrArg (h * ·) (Finset.card_sdiff_add_card_eq_card hj)
    rw [Nat.mul_add] at eq
    cases k with
    | zero => rw [mul_zero] at quota; omega
    | succ k =>
      rw [Nat.mul_succ] at quota
      have js := hj.trans w.subset
      refine ih k (Nat.lt_succ_self k) (w.remove hj) (r := r + q*j.card)
        (fun x => (hf x).mul ((A.group_buys hy).2 x)) ?_ (by omega) (kill.step js hy)
      have sum := congrArg (q * ·) (Finset.card_sdiff_add_card_eq_card js)
      rw [Nat.mul_add] at sum
      omega


omit [Fintype B] in
lemma pin_split (P : X → ℚ) (s : Finset B) (x : B → X) :
    (∏ i ∈ s, P (x i)) = ∑ z : Fin s.card → X, tpow P s.card z * pin s z x := by
  simp [pin,← prod_select,mul_ite]

omit [Fintype X] in
lemma Fixed.pin {s : Finset B} (hs : 2*s.card ≤ d) (y : Fin s.card → X) :
    Fixed Finset.univ (Finset.univ \ s) (pin s y) d where
  subset := Finset.subset_univ _
  few := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s)
    omega
  digit x := by unfold Lift.pin; split <;> first | exact Coeff.one | exact Coeff.zero
  depends := by
    intro x z h
    rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] at h
    have eq : select s x = select s z := funext fun i => h _ (s.equivFin.symm i).property
    simp only [Lift.pin,eq]

lemma few (hD : 2 ≤ D) (hx : Fintype.card X ≤ 2^p)
    (hz : ∀ x, Whole (Z x)) (e : ∀ x, Z x = U x + N x)
    (hu : ∀ x, Clears D h (U x)) (hn : ∀ x, |(D:ℚ)^l * N x| ≤ 1)
    (fast : ∀ m : ℕ, d < 2*m →
      Fintype.card B + (p*Fintype.card B + (r+q*Fintype.card B)) < l*m)
    (hf : ∀ x, Coeff r (f x)) (kill : Kills f (A.bank d Finset.univ (h+1)))
    (s : Finset B) (hs : 2*s.card ≤ d) (P : X → ℚ) :
    ∑ x, f x * ((∏ i ∈ s, P (x i)) * ∏ i ∈ Finset.univ \ s, Z (x i)) = 0 := by
  simp only [pin_split P s,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro z _
  simp_rw [mul_assoc, mul_left_comm (f _) (tpow P s.card z), ← Finset.mul_sum]
  apply mul_eq_zero_of_right
  simp only [split e (Finset.univ \ s),Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  have js := Finset.mem_powerset.mp hj
  simp_rw [← mul_assoc (f _) (pin s z _)]
  apply process A
  intro y hy
  refine descend hD hx hz e hu hn fast ((Fixed.pin hs z).remove js)
    (r := r + q*j.card) (fun x => (hf x).mul ((A.group_buys hy).2 x)) ?_ ?_
    (kill.step (Finset.subset_univ _) hy)
  · have sum := congrArg (q * ·) (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ j))
    rw [Nat.mul_add,Finset.card_univ] at sum
    omega
  · rw [Nat.mul_comm (Fintype.card B)]
    exact Nat.mul_le_mul_left _ (Finset.card_le_univ _)

/-- One block with simultaneous divisible and small errors. The
selector count includes just h+1 groups. In particular it depends
on the denominator exponent, never the size of P. -/
theorem divisible (hD : 2 ≤ D) (hx : Fintype.card X ≤ 2^p)
    (ht : ∀ x, Coeff q (T x)) (eq : ∀ x, T x = P x + (U x + N x))
    (hp : ∀ x, Divides D l (P x)) (clear : ∀ x, Clears D h (N x))
    (hn : ∀ x, |(D:ℚ)^l * N x| ≤ 1)
    (fast : ∀ m : ℕ, d < 2*m →
      Fintype.card B + (p*Fintype.card B + (r+q*Fintype.card B)) < l*m)
    (hf : ∀ x, Coeff r (f x)) (kill : Kills f (A.bank d Finset.univ (h+1))) :
    ∑ x, f x * ∏ i, T (x i) = 0 := by
  let Z (x : X) := U x + N x
  have hz (x : X) : Whole (Z x) := by
    rw [show Z x = T x - P x by rw [eq]; unfold Z; ring]
    exact Whole.sub (ht _).whole (hp _).whole
  have hu (x : X) : Clears D h (U x) := by
    rw [show U x = Z x - N x by unfold Z; ring]
    exact (hz x).clears.sub (clear x)
  let m := p*Fintype.card B + (r+q*Fintype.card B)
  have bound : |∑ x, f x * ∏ i, T (x i)| ≤ 2^m := by
    apply abs_sum_le (tuple_count hx)
    intro x
    have c := Coeff.prod (f := fun i => T (x i)) (b := fun _ => q) (fun i => ht (x i))
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_comm] at c
    exact ((hf x).mul c).bound
  refine Divides.small hD (e := m+1) ?_ bound (Nat.lt_succ_self _)
  simp only [split (U := P) (N := Z) eq,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Divides.sum
  intro s _
  by_cases small : 2*s.card ≤ d
  · rw [few hD hx hz (fun _ => rfl) hu hn fast hf kill s small P]
    exact Divides.zero
  have hi := fast s.card (by omega)
  refine Divides.mono (e := l*s.card) ?_ (by unfold m; omega)
  apply Divides.sum
  intro x _
  rw [mul_left_comm]
  exact (Divides.prod s fun _ _ => hp _).mul_right
    (Whole.mul (hf x).whole (Whole.prod _ fun i _ => hz _))

end AtgCheck.Lift
