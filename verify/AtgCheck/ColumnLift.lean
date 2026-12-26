import AtgCheck.ColumnStripes

/-! After the transpose and the second sort, every inverted pair
has separation less than s². A full and a shifted sort finish the job. -/
noncomputable section
namespace AtgCheck.Column
open scoped Classical
open Finset

variable {R : Type} [LinearOrder R] {n r s : ℕ}

variable {u v w x y : Fin (r*s) → R}

lemma threshold (p : Pass (stripe s) u v) (a : Fin s) (i : Fin r) (t : R) :
    v (slot i a) ≤ t ↔ i.val < pop v t a := by
  have mono : Monotone (fun j => v (slot (r:=r) j a)) :=
    fun _ _ h => p.sorted _ _ (slot_mono _ h) (by rw [stripe_slot,stripe_slot])
  rw [pop]
  unfold flag
  rw [Finset.sum_boole,Nat.cast_id]
  constructor
  · intro le
    have sub : Iic i ⊆ univ.filter (fun j => v (slot j a) ≤ t) :=
      fun j hj => mem_filter.mpr ⟨mem_univ _,(mono (mem_Iic.mp hj)).trans le⟩
    simpa only [Fin.card_Iic,Nat.succ_le_iff] using Finset.card_le_card sub
  intro big
  by_contra! gt
  have sub : univ.filter (fun j => v (slot j a) ≤ t) ⊆ Iio i := by
    intro j hj
    apply mem_Iio.mpr
    by_contra! ge
    exact gt.not_ge ((mono ge).trans (mem_filter.mp hj).2)
  have le := Finset.card_le_card sub
  rw [Fin.card_Iio] at le
  omega

lemma narrow (hr : s ∣ r) (p : Pass (col r) u v) (q : Pass (stripe s) v w)
    (i j : Fin (r*s)) (bad : w j < w i) : j.val < i.val + s*s := by
  obtain ⟨m,rfl⟩ := hr
  obtain ⟨⟨k,a⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨l,b⟩,rfl⟩ := finProdFinEquiv.surjective j
  change w (slot l b) < w (slot k a) at bad
  have left := not_lt.mp (mt (threshold q a k (w (slot l b))).mpr bad.not_ge)
  have right := (threshold q b l (w (slot l b))).mp le_rfl
  rw [preserve q] at left right
  have size := spread p (w (slot l b)) b a
  have le := Nat.mul_le_mul_left s (show l.val + 1 ≤ k.val + s by omega)
  rw [Nat.mul_add,mul_one,Nat.mul_add] at le
  rw [finProdFinEquiv_apply_val,finProdFinEquiv_apply_val]
  dsimp only
  omega

def half (r : ℕ) (i : Fin n) := (i.val+r/2)/r

lemma half_mono (r : ℕ) : Monotone (half (n:=n) r) :=
  fun _ _ h => Nat.div_le_div_right (Nat.add_le_add_right h _)

lemma window {i j : Fin n} (pos : 0 < r) (ord : i ≤ j)
    (cross : col r i ≠ col r j) (near : j.val < i.val+r/2) : half r i = half r j := by
  have step : i.val/r < j.val/r := lt_of_le_of_ne (Nat.div_le_div_right ord) cross
  have lo := (Nat.div_lt_iff_lt_mul pos).mp step
  have hi := (Nat.le_div_iff_mul_le pos).mp (le_refl (j.val/r))
  apply le_antisymm (half_mono r ord)
  apply le_trans (b:=j.val/r)
  · apply Nat.le_of_lt_succ
    rw [half,Nat.div_lt_iff_lt_mul pos,Nat.succ_mul]
    omega
  rw [half,Nat.le_div_iff_mul_le pos]
  omega

theorem sorted (pos : 0 < r) (hr : s ∣ r) (bound : 2*(s*s) ≤ r)
    (p : Pass (col r) u v) (q : Pass (stripe s) v w)
    (d : Pass (col r) w x) (e : Pass (half r) x y) : Monotone y := by
  apply e.finish (half_mono _)
  intro i j le bad
  have cross : col r i ≠ col r j := fun h => bad.not_ge (d.sorted i j le h)
  obtain ⟨a,ia,hi⟩ := d.left i
  obtain ⟨b,bj,hj⟩ := d.right j
  have near := narrow hr p q a b ((hj.trans_lt bad).trans_le hi)
  exact window pos le cross (by omega)

end AtgCheck.Column
