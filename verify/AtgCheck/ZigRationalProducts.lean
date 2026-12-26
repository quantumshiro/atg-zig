import AtgCheck.ZigNormalize

/-! Exact i128 to i256 promotions and cross-products. All public
rational arithmetic uses the same checked source normalizer. -/
set_option maxRecDepth 4096
namespace AtgCheck.Zig.Scalar
namespace Fraction
variable {n d x y : ℤ} {p fuel : ℕ} {q r : ℚ}
variable {Γ : Ctx} {s : Store Γ} {f : Links}

theorem call_normalized {a b : Term Γ (I .w256)} (enough : 512 ≤ fuel)
    (ea : a.eval p (links p fuel f) s = .ok n) (eb : b.eval p (links p fuel f) s = .ok d)
    (hn : Safe 256 n) (hd : Safe 256 d) :
    (Term.binary .normalized a b).eval p (links p fuel f) s = fraction n d := by
  rw [Term.eval,ea,ok_bind,eb,ok_bind,Binary.eval]
  exact call _ _ enough hn hd

theorem promote {a : Term Γ (I .w128)} (mode : Cast)
    (ea : a.eval p f s = .ok x) (hx : SignedFits 128 x) :
    (Term.unary (Unary.castI (v := .w256) mode) a).eval p f s = .ok x := by
  rw [Term.eval,ea,ok_bind,Unary.eval]
  exact checked (p := p) (w := .w256) (widen128 hx).fits mode.failure

theorem product_eval {a b : Term Γ (I .w128)}
    (ea : a.eval p f s = .ok x) (eb : b.eval p f s = .ok y)
    (hx : SignedFits 128 x) (hy : SignedFits 128 y) :
    (product a b).eval p f s = .ok (x*y) := by
  rw [product,Term.eval,promote .asTy ea hx,ok_bind,promote .implicit eb hy,ok_bind,
    Binary.eval,Integer.eval]
  exact checked (p := p) (w := .w256) (product_safe hx hy).fits

theorem init_run (p : ℕ) (f : Links) (enough : 512 ≤ fuel)
    (hn : SignedFits 128 n) (hd : SignedFits 128 d) :
    init.run p fuel (links p fuel f) (n,d,()) = fraction n d := by
  rw [init,Method.result]
  change (Code.ret _).result _ _ _ _ = _
  rw [Code.result_ret]
  refine call_normalized enough ?_ ?_ (widen128 hn) (widen128 hd)
  · exact promote _ rfl hn
  exact promote _ rfl hd

def InitCorrect (m : Method ND Q) : Prop :=
  ∀ p fuel f (n d : ℤ), 512 ≤ fuel → SignedFits 128 n → SignedFits 128 d →
    m.run p fuel (links p fuel f) (n,d,()) = fraction n d

theorem init_correct : InitCorrect init := by
  intro p fuel f n d h hn hd
  exact init_run p f h hn hd

theorem crossA_eval (p : ℕ) (f : Links) (hq : Representable q) (hr : Representable r) :
    crossA.eval p f (pair q,pair r,()) = .ok (q.num * (r.den : ℤ)) :=
  product_eval rfl rfl hq.1 hr.2

theorem crossB_eval (p : ℕ) (f : Links) (hq : Representable q) (hr : Representable r) :
    crossB.eval p f (pair q,pair r,()) = .ok (r.num * (q.den : ℤ)) :=
  product_eval rfl rfl hr.1 hq.2

theorem dens_eval (p : ℕ) (f : Links) (hq : Representable q) (hr : Representable r) :
    dens.eval p f (pair q,pair r,()) = .ok ((q.den : ℤ) * r.den) :=
  product_eval rfl rfl hq.2 hr.2

theorem recombine (q : ℚ) : Rat.divInt q.num (q.den : ℤ) = q := by
  rw [Rat.divInt_eq_div,Int.cast_natCast,Rat.num_div_den]

theorem den_pos (q : ℚ) : 0 < (q.den : ℤ) := Int.natCast_pos.mpr q.den_pos

theorem cross_small (hq : Representable q) (hr : Representable r) :
    (q.num * (r.den : ℤ)).natAbs < 2^254 :=
  positive_product hq.1 hr.2 (den_pos r)

end Fraction
end AtgCheck.Zig.Scalar
