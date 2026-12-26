import AtgCheck.Regrouped

/-! After repacking, a new base is either a group table or an
auxiliary attached to that group. The bounds use the measured
multiplicity of this attachment. -/
noncomputable section
namespace AtgCheck.Repack
open Finset Walsh
open scoped BigOperators Classical
variable {H I J V W : Type} [Field H] [Fintype H] [Fintype I] [Fintype V] [Fintype W]
  {c : Grid H V} {f : V → Rows H I} {M : J → H →+ Bits I} {p : Pick H J}
  {N : Network V} {x D : ℝ} {R : ℕ}

structure Owner (c : Grid H V) (K : ℕ) (o : W → c.Root) : Prop where
  surj : Function.Surjective o
  copies : ∀ z, (univ.filter fun w => o w = z).card ≤ K

variable {K : ℕ} {o : W → c.Root} {y : W → c.Lane I → ℝ}
  {m : ℝ} {f' : c.Root → c.Lane I → ℝ}

omit [Field H] [Fintype H] in
lemma Owner.total (b : Owner c K o) (z : c.Root → ℝ) (pos : ∀ v,0≤z v) :
    ∑ w, z (o w) ≤ K * ∑ v, z v := by
  rw [← sum_fiberwise_of_maps_to' (g:=o) (t:=univ) (fun _ _ => mem_univ _) z,mul_sum]
  refine sum_le_sum (fun v _ => ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (b.copies v)) (pos v)

omit [Field H] [Fintype H] in
lemma Owner.bases (b : Owner c K o) :
    Fintype.card c.Root ≤ Fintype.card W ∧ Fintype.card W ≤ K*Fintype.card c.Root := by
  have u := b.total (fun _ => 1) (by intros;norm_num)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at u
  exact ⟨Fintype.card_le_of_surjective _ b.surj,by exact_mod_cast u⟩

abbrev nodes (V H I : Type) [Fintype V] [Fintype H] [Fintype I] :=
  Fintype.card V*Fintype.card H*Fintype.card (Bits I)
abbrev size (W L : Type) [Fintype W] [Fintype L] := Fintype.card W*Fintype.card L

lemma counts (a : Balanced N f M R x D c p) (b : Owner c K o) :
    nodes V H I ≤ size W (c.Lane I)*R ∧ size W (c.Lane I)*R ≤ 6*K*nodes V H I := by
  have e := positions a
  constructor
  · exact e.1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ b.bases.1))
  · refine (Nat.mul_le_mul_right R
      (Nat.mul_le_mul_right (Fintype.card (c.Lane I)) b.bases.2)).trans ?_
    unfold nodes
    simpa only [mul_comm,mul_left_comm,mul_assoc] using Nat.mul_le_mul_left K e.2

def Bounded (o : W → c.Root) (f : V → Rows H I) (M : J → H →+ Bits I) (p : Pick H J)
    (y : W → c.Lane I → ℝ) := ∀ w l, y w l ≤ 2*c.amount f M p (o w) l

omit [Fintype W] in
lemma peak (a : Balanced N f M R x D c p) (b : Bounded o f M p y)
    {z : ℝ} (hz : 0≤z) (cap : ∀ v g i, f v g i ≤ z) (w l) :
    y w l ≤ 2*R*z := by
  have e : c.t (o w).1 ≤ R := a.scale ▸ Nat.le_of_dvd c.rpos (c.divides _)
  refine (b w l).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  unfold Grid.amount Grid.total work
  refine (sum_le_sum (fun _ _ => cap _ _ _)).trans ?_
  rw [sum_const,nsmul_eq_mul,Grid.group_size]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast e) hz

omit [Fintype W] in
lemma maximum_mean (a : Balanced N f M R x D c p) (b : Bounded o f M p y)
    (hx : 0≤x) (cut : ∀ w, (o w).1 ∈ bad f c.stripe x p → ∀ l, y w l ≤ x) (w) :
    (𝔼 l, y w l) ≤ 4*R*x := by
  by_cases h : (o w).1 ∈ bad f c.stripe x p
  · have u : 1≤(R:ℝ) := by exact_mod_cast (a.scale ▸ c.rpos : 1≤R)
    have q : 0<c.Q := Nat.pos_of_mul_pos_right (c.height.symm ▸ Fintype.card_pos)
    have : NeZero c.Q := ⟨q.ne'⟩
    exact (expect_le univ_nonempty (fun i _ => cut w h i)).trans (by nlinarith)
  have u := avg_mono (b w)
  rw [← mul_expect] at u
  linarith only [u,normal a h]

end AtgCheck.Repack
