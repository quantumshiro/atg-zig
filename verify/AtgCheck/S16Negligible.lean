import AtgCheck.S16Framework
import AtgCheck.S16Schedule

/-! The real and dyadic errors are uniformly negligible at every
fixed power. No upper bound on the number of parameters occurs. -/
noncomputable section
namespace AtgCheck.Transfer.Growth
open OAI.NumberTheory.Transcendence Tensor
open Filter
open scoped Classical Topology
variable {J : Scale} {m t d h N : ℕ → ℕ} {M P ε : ℕ → ℝ}

theorem unit_eq (k : ℕ) : Radix.unit k = (2:ℝ)^(-(k:ℝ)) := by
  rw [Radix.unit,←Real.rpow_intCast]
  simp

theorem entry_count {I : ℕ → Type} [∀ i, Fintype (I i)]
    (width : Poly J (fun i => bits (I i))) :
    Envelope J none (fun i => (Fintype.card (I i):ℝ)) := by
  apply Envelope.ordinary width
  filter_upwards with i
  rw [abs_of_nonneg (Nat.cast_nonneg _),bits,Nat.card_eq_fintype_card]
  rcases (Nat.cast_nonneg (α:=ℝ) (Fintype.card (I i))).eq_or_lt with e|e
  · rw [←e];positivity
  rw [Real.rpow_logb (by norm_num) (by norm_num) e]

theorem power_count (n : Envelope J none (fun i => (N i:ℝ)))
    (p : Poly J (fun i => (t i:ℝ))) :
    Envelope J none (fun i => ((N i ^ t i:ℕ):ℝ)) := by simpa using n.pow p

theorem negligible {D : ℕ}
    (size : Envelope J none (fun i => (N i:ℝ)))
    (count : Envelope J none (fun i => (m i:ℝ)))
    (power : Poly J (fun i => (t i:ℝ)))
    (degree : Poly J (fun i => (d i:ℝ)))
    (mass : Envelope J none (fun i => (h i:ℝ)))
    (params : Envelope J (some D) M) (prec : Super J P) :
    Tiny J (fun i => N i * Products.error (m i) (t i) (d i) (h i)
      (fine D (J i)) (cutoff (P i)) (M i)) := by
  have H : Envelope J none (fun i => Products.mass (m i) (t i) (h i)) :=
    count.mul (mass.pow power)
  have k : Poly J (fun i => (Products.degree (t i) (d i):ℝ)) :=
    by simpa [Products.degree] using (Poly.const J 1).add (power.mul degree)
  have r := (((size.promote (some D)).mul (k.envelope _)).mul
    ((H.promote _).mul ((params.add (Envelope.const _ _ 1)).pow k))).small (fine_super J D)
  have digits : Envelope J none (fun i => Radix.mass (fine D (J i))) :=
    (Envelope.const _ _ 2).mul (((Envelope.const _ _ 2).mul (fine_magnitude J D)).add
      (Envelope.const _ _ 1))
  have a := ((size.mul H).mul (digits.pow k)).low (super_cutoff prec)
  apply (r.add a).mono
  filter_upwards with i
  unfold Products.error Products.rounding Products.discarded
  rw [unit_eq,unit_eq]
  exact le_of_eq (congrArg abs (by ring))

theorem error_negligible {D : ℕ}
    (size : Envelope J none (fun i => (N i:ℝ)))
    (count : Envelope J none (fun i => (m i:ℝ)))
    (power : Poly J (fun i => (t i:ℝ)))
    (degree : Poly J (fun i => (d i:ℝ)))
    (mass : Envelope J none (fun i => (h i:ℝ)))
    (params : Envelope J (some D) M) (prec : Super J P) (loss : Tiny J ε) :
    Tiny J (fun i => Products.errorSq (N i) (m i) (t i) (d i) (h i)
      (fine D (J i)) (cutoff (P i)) (M i) (ε i)) := by
  have e := negligible size count power degree mass params prec
  have low : Tiny J (fun i => (N i:ℝ)*(Products.error (m i) (t i) (d i) (h i)
      (fine D (J i)) (cutoff (P i)) (M i))^2) := by
    apply e.square.le
    filter_upwards with i
    rw [mul_pow]
    refine ⟨by positivity,mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)⟩
    exact_mod_cast (show N i ≤ N i ^ 2 from Nat.le_self_pow (by decide) _)
  simpa only [Products.errorSq,mul_assoc] using
    (loss.scaled (Poly.const J 2)).add (low.scaled (Poly.const J 2))

theorem budget {I : ℕ → Type} (width : Poly J (fun i => bits (I i)))
    (power : Poly J (fun i => (t i:ℝ))) (prec : Super J P) (loss : Tiny J ε) :
    ∀ᶠ i in atTop, Budget (I i) (t i) (precision (P i)) (cutoff (P i)) (ε i) := by
  have f : Tiny J (fun i => fraction (ε i) (cutoff (P i)) (precision (P i))) :=
    (loss.sqrt.scaled (Poly.const J 6)).add (sparse prec)
  have l := (f.scaled (Poly.const J 3)).mul (power.mul width)
  filter_upwards [(super_precision prec).dominates (Poly.const J 2),
    (sparse prec).upper zero_lt_one,loss.upper (by norm_num : (0:ℝ)<1/4),
    f.upper (by norm_num : (0:ℝ)<1/2),l.upper zero_lt_one] with i hq hb he hr hl
  rw [div_le_one (by linarith)] at hb
  exact ⟨by exact_mod_cast hq,by exact_mod_cast hb,he,hr,hl⟩

end AtgCheck.Transfer.Growth
