import AtgCheck.ZigGenericDispatch
import AtgCheck.ZigScalarBounds

/-! Checked signed division. The pre-test excludes the only
overflowing quotient, so both remainder and division primitives
are safe even at the minimum representable value. -/
set_option maxRecDepth 4096
namespace AtgCheck.Zig.Family.Ops
variable {K R : Type} {p fuel : ℕ} {f : Frame K}
variable {w : ℕ} {x y : ℤ}

def signedFrame (w : ℕ) : Frame ℤ where
  profile := .signed w
  supplied := { zero := 0, one := 1 }
  embed := id
  project := id

def narrow (w : ℕ) (x : ℤ) (e : Stop := .err .overflow) : Result ℤ :=
  if -(2^(w-1):ℤ) ≤ x ∧ x < 2^(w-1) then .ok x else .error e

theorem checked_signed (w : ℕ) (x : ℤ) (e : Stop) :
    (signedFrame w).checked x e = narrow w x e := by
  simp [Frame.checked,signedFrame,Frame.min,Profile.bits,narrow]

theorem linked_signed (p fuel w : ℕ) (x : ℤ) (e : Stop) :
    (link p fuel (signedFrame w)).checked x e = narrow w x e := checked_signed w x e

lemma remainder_fits (x : ℤ) (hy : SignedFits w y) (hz : y ≠ 0) : SignedFits w (x.tmod y) := by
  apply Scalar.Safe.fits
  rw [Scalar.Safe,Int.natAbs_tmod]
  exact (Nat.mod_lt _ (Int.natAbs_pos.mpr hz)).trans_le (Scalar.magnitude hy)

lemma tdiv_fits (hx : SignedFits w x) (hz : y ≠ 0)
    (he : ¬(y = -1 ∧ x = -(2^(w-1):ℤ))) : SignedFits w (x.tdiv y) := by
  by_cases hy : y = 1
  · rw [hy,Int.tdiv_one]
    exact hx
  by_cases hm : y = -1
  · rw [hm,Int.tdiv_neg,Int.tdiv_one]
    unfold SignedFits at *
    omega
  apply Scalar.Safe.fits
  rw [Scalar.Safe,Int.natAbs_tdiv]
  change x.natAbs / y.natAbs < _
  by_cases h : x = 0
  · rw [h,Int.natAbs_zero,Nat.zero_div]
    positivity
  exact (Nat.div_lt_self (Int.natAbs_pos.mpr h) (by omega)).trans_le (Scalar.magnitude hx)

def signedDivision (w : ℕ) (x y : ℤ) : Result ℤ :=
  if y = 0 then .error (.err .divisionByZero)
  else if y = -1 ∧ x = -(2^(w-1):ℤ) then .error (.err .overflow)
  else if y ∣ x then .ok (x.tdiv y) else .error (.err .nonExactDivision)

lemma division_finishes (w : ℕ) (x y : ℤ) :
    signedDivision w x y ≠ .error (.trap .missingReturn) := by
  unfold signedDivision
  split_ifs <;> nofun

private theorem min_check (p fuel w : ℕ) (x y : ℤ) :
    (Term.and (.and (.flag .signed) (.binary (.builtinEq .eq) g₁ .minusOne))
      (.binary (.builtinEq .eq) g₀ .minInt) : Term AB .boolean).eval p
        (link p fuel (signedFrame w)) (x,y,()) =
          .ok (decide (y = -1 ∧ x = -(2^(w-1):ℤ))) := by
  by_cases h : y = -1 <;>
    simp [Term.eval,Slot.get,link,signedFrame,Profile.bits,Frame.min,Flag.eval,
      Profile.integer,ok_bind,Binary.eval,Cmp.eval,h] <;> rfl

private def quotient : Code .data AB :=
  .guard (.binary (.builtinEq .ne) (.binary .rem g₀ g₁) .numZero) (.err .nonExactDivision) <|
  .ret (.binary .divTrunc g₀ g₁)

private theorem quotient_eq (p fuel : ℕ) (hx : SignedFits w x) (hy : SignedFits w y) (hz : y ≠ 0)
    (he : ¬(y = -1 ∧ x = -(2^(w-1):ℤ))) :
    quotient.result p fuel (link p fuel (signedFrame w)) (x,y,()) = signedDivision w x y := by
  have rm : (link p fuel (signedFrame w)).checked (x.tmod y) (.trap .overflow) =
      .ok (x.tmod y) := (linked_signed _ _ _ _ _).trans (if_pos (remainder_fits x hy hz))
  have dv : (link p fuel (signedFrame w)).checked (x.tdiv y) (.trap .overflow) =
      .ok (x.tdiv y) := (linked_signed _ _ _ _ _).trans (if_pos (tdiv_fits hx hz he))
  have pr : (link p fuel (signedFrame w)).project = id := rfl
  have em : (link p fuel (signedFrame w)).embed = id := rfl
  simp only [quotient,Code.result_guard_error,Code.result_ret,Term.eval,Slot.get,ok_bind,
    Binary.eval,pr,em,id_eq,if_neg hz,rm,dv,Cmp.eval,ne_eq,← Int.dvd_iff_tmod_eq_zero,
    decide_eq_true_eq,signedDivision,if_neg he]
  split_ifs <;> rfl

theorem signedDiv_eq (p fuel : ℕ) (hx : SignedFits w x) (hy : SignedFits w y) (hz : y ≠ 0) :
    signedDiv.result p fuel (link p fuel (signedFrame w)) (x,y,()) = signedDivision w x y := by
  change (Code.guard _ (.err .overflow) quotient).result p fuel
    (link p fuel (signedFrame w)) (x,y,()) = _
  simp only [Code.result_guard_error,min_check,ok_bind,decide_eq_true_eq]
  by_cases he : y = -1 ∧ x = -(2^(w-1):ℤ)
  · rw [if_pos he,signedDivision,if_neg hz,if_pos he]
  rw [if_neg he,quotient_eq _ _ hx hy hz he]

end AtgCheck.Zig.Family.Ops
