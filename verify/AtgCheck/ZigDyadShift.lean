import AtgCheck.ZigDyadGap

/-! Narrow shift counts and exact signed left shifts. The machine
models high-bit truncation by a balanced remainder. In the small-gap
branch that remainder is the unbounded product. -/
set_option maxRecDepth 4096
namespace AtgCheck.Zig.Scalar
variable {bits a : ℕ} {m : ℤ}

lemma bmod_eq (hb : 0 < bits) (h : SignedFits bits m) :
    m.bmod (2^bits) = m := by
  have ht : (((2^bits : ℕ) : ℤ)) = (2:ℤ)^(bits-1)*2 := by
    rw [← pow_succ,Nat.sub_add_cancel hb]
    simp
  unfold SignedFits at h
  apply Int.bmod_eq_of_le <;> rw [ht] <;> omega

lemma leftShift_eq (ha : a < bits) (hm : SignedFits bits (m*2^a)) :
    leftShift bits m a = .ok (m*2^a) := by
  rw [leftShift,if_pos ha,bmod_eq (Nat.zero_le a |>.trans_lt ha) hm]

lemma toUnsigned_eq {w : Width} {p : ℕ} (hz : 0 ≤ m) (h : Fits (w.bits p) m.toNat) :
    toUnsigned p w m = .ok m.toNat := by
  rw [toUnsigned,if_neg hz.not_gt]
  exact if_pos h

namespace Dyad
variable {p fuel : ℕ} {x y : Pair} {e : ℤ} {Γ : Ctx} {f : Links} {s : Store Γ}

private theorem delta_eval {z : Term Γ D} {b : Term Γ (I .w64)}
    (hz : z.eval p f s = .ok x) (he : b.eval p f s = .ok e)
    (hx : Valid x) (hl : e ≤ x.2) (hu : x.2-e < 128) :
    (Term.binary (.int .sub) (.unary (.castI .implicit) (.unary .exponent z)) b).eval p f s =
      .ok (x.2-e) := by
  have a : (Term.unary .exponent z).eval p f s = .ok x.2 := by
    rw [Term.eval,hz,ok_bind,Unary.eval]
  rw [Term.eval,promote _ a hx.2.2,ok_bind,he,ok_bind,Binary.eval,Integer.eval]
  exact checked (w := .w64) (p := p)
    (by change SignedFits 64 _; unfold SignedFits; omega)

theorem shift_eval {z : Term Γ D} {b : Term Γ (I .w64)}
    (hz : z.eval p f s = .ok x) (he : b.eval p f s = .ok e)
    (hx : Valid x) (hl : e ≤ x.2) (hu : x.2-e < 128) :
    (shift z b).eval p f s = .ok (scaled x e) := by
  have a : (Term.unary .mantissa z).eval p f s = .ok x.1 := by
    rw [Term.eval,hz,ok_bind,Unary.eval]
  have t := toUnsigned_eq (w := .w8) (p := p) (sub_nonneg.mpr hl)
    (by change (x.2-e).toNat < 256; omega)
  rw [shift,Term.eval,Fraction.promote _ a hx.2.1,ok_bind,Term.eval,delta_eval hz he hx hl hu,
    ok_bind,Unary.eval]
  change (toUnsigned p .w8 (x.2-e) >>= fun k => leftShift 256 x.1 k) = _
  rw [t,ok_bind]
  have h : Safe 256 (scaled x e) := (scaled_small hx hu).trans (by decide)
  exact leftShift_eq (a := (x.2-e).toNat) (by omega) h.fits

lemma min_fits (hx : Valid x) (hy : Valid y) : SignedFits 32 (min x.2 y.2) := by
  rcases min_choice x.2 y.2 with h | h
  · rw [h]; exact hx.2.2
  rw [h]; exact hy.2.2

lemma max_fits (hx : Valid x) (hy : Valid y) : SignedFits 32 (max x.2 y.2) := by
  rcases max_choice x.2 y.2 with h | h
  · rw [h]; exact hx.2.2
  rw [h]; exact hy.2.2

end Dyad
end AtgCheck.Zig.Scalar
