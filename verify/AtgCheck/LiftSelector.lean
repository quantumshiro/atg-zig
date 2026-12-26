import AtgCheck.LiftSmall

/-! Converting the selector cost of a test into actual direct copies.
A single chunk pays for up to 2^b rows on a common signed digit plane.
The height of the resulting integral row is independent of precision. -/
noncomputable section
namespace AtgCheck.Lift
open OAI.NumberTheory.HeckeWeil.Flats OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorRate
open Filter Paper
open scoped Classical Pointwise

open TensorClass
variable {I X S : Type} [Fintype I] [Fintype X] [Finite S] [Nonempty S]
  {L : Layout S X} {v : Obj ℚ S} {w : I → X → ℚ} {g : X → ℚ} {a b p q k d : ℕ}

lemma chunk (hi : Fintype.card I ≤ 2^b)
    (hw : ∀ i, v.Res (Raw.of L (w i)).obj) (c : I → ℚ) :
    (v * coin ℚ S ^ b).Res (Raw.of L (fun x => ∑ i, c i * w i x)).obj := by
  have h : tensorClass (Raw.of L (fun x => ∑ i, c i * w i x)).obj ≤
      ∑ _ : I, tensorClass v := by
    refine (tensorClass_le_sum L _ (fun _ : I => tensorClass v)).mpr
      ⟨fun i x => c i * w i x,by funext x; simp,fun i => tensorClass_le.mpr ?_⟩
    refine (hw i).trans ?_
    rw [Obj.res_obj]
    change L.Res (w i) L _
    simpa only [id_eq,mul_comm] using Layout.res_pull_mul (w i) L.local_id (L.pure_const (c i))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  apply tensorClass_le.mp
  rw [tensorClass_mul,mul_comm (tensorClass v),tensorClass_pow,coin,diag_fin,← Nat.cast_pow]
  exact h.trans (Ordinary.products (tensorClass_le_card _ _ hi le_rfl) le_rfl)

omit [Fintype X] [Finite S] [Nonempty S] in
lemma buckets (hi : Fintype.card I ≤ 2^a * 2^b) :
    ∃ f : I → Fin (2^a), ∀ j, Fintype.card {i // f i = j} ≤ 2^b := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (β := Fin (2^a) × Fin (2^b))
    (by simpa only [Fintype.card_prod,Fintype.card_fin] using hi)
  refine ⟨fun i => (e i).1,fun j => ?_⟩
  let z (i : {i // (e i).1 = j}) := (e i.val).2
  have inj : Function.Injective z := fun i k eq => Subtype.ext (e.injective
    (Prod.ext (i.prop.trans k.prop.symm) eq))
  exact (Fintype.card_le_of_injective z inj).trans (Fintype.card_fin _).le

theorem spend (hx : Fintype.card X ≤ 2^p) (hi : Fintype.card I ≤ 2^a * 2^b)
    (hw : ∀ i x, Coeff q (w i x))
    (hr : ∀ i, v.Res (Raw.of L (w i)).obj)
    (hd : 3*p+q+1+k ≤ d) (ht : Stamp.Test (d+k) w g) :
    ∃ (J : Type) (_ : Fintype J), Fintype.card J ≤ (d+d+1)*2^a ∧
      ∃ (y : J → X → ℚ) (z : J → ℤ), (∀ i x, Coeff (b+q) (y i x)) ∧
        (∀ i, (v * coin ℚ S ^ b).Res (Raw.of L (y i)).obj) ∧
        ∀ x, Near k (g x) (∑ i, 2^z i * y i x) := by
  obtain ⟨t,htd,c,hc,near⟩ := Comparison.of_test hx hw hd ht
  choose digits eq using fun i => Stamp.exists_digits ((hc i).mono
    (show t+d ≤ d+d by omega))
  obtain ⟨f,card⟩ := buckets hi
  let J := Fin (d+d+1) × Fin (2^a)
  let y (j : J) (x : X) := ∑ i : {i // f i = j.2}, (digits i.val j.1 : ℚ) * w i.val x
  let z (j : J) := (j.1.val:ℤ) - t
  refine ⟨J,inferInstance,by simp [J],y,z,?_,?_,?_⟩
  · intro j x
    refine Coeff.sum (m := q) (fun i => ?_) ?_
    · exact ((Coeff.sign _).mul (hw _ x)).mono (by omega)
    rw [Nat.card_eq_fintype_card]
    exact Nat.add_le_add_right ((Nat.clog_le_iff_le_pow (by decide)).mpr (card _)) _
  · exact fun j => chunk (w := fun i : {i // f i = j.2} => w i.val)
      (card _) (fun i => hr _) (fun i => (digits i.val j.1 : ℚ))
  intro x
  have split (i : I) : c i / 2^t * w i x =
      ∑ j, 2^((j.val:ℤ)-t) * ((digits i j : ℚ) * w i x) := by
    rw [← eq i,Finset.sum_div,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [zpow_sub₀ (by norm_num : (2:ℚ) ≠ 0),zpow_natCast,zpow_natCast]
    ring
  have h := near x
  simp_rw [split] at h
  rw [Finset.sum_comm] at h
  rw [Fintype.sum_prod_type]
  convert h using 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [z,y,Finset.mul_sum]
  exact Fintype.sum_fiberwise f (fun i => 2^((j.val:ℤ)-t) * ((digits i j : ℚ) * w i x))

end AtgCheck.Lift
