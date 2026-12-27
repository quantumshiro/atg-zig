import AtgCheck.ZigGenericRecords
import AtgCheck.ZigRationalOrder

/-! Ops(Rational) linked to every needed source method, including
the Euclidean gcd. Successful results denote the corresponding
rational operations and the only arithmetic exception is overflow,
apart from a separate zero-divisor error. -/
namespace AtgCheck.Zig.Family
open Scalar
variable {p fuel : ℕ} {l : Links} {x y : Pair} {a b : ℚ}
namespace RationalOps

def rep (x : Pair) (a : ℚ) : Prop := Fraction.Representable a ∧ x = Fraction.pair a

def frame (p fuel : ℕ) (l : Links) : Frame Pair where
  profile := .record false
  supplied := {
    zero := (0,1)
    one := (1,1)
    fromInt := fun n => Fraction.int.run p fuel l (n,())
    eql := fun x y => Fraction.eql.run p fuel l (x,y,())
    add := fun x y => Fraction.add.run p fuel (Fraction.links p fuel l) (x,y,())
    sub := fun x y => Fraction.sub.run p fuel (Fraction.links p fuel l) (x,y,())
    mul := fun x y => Fraction.mul.run p fuel (Fraction.links p fuel l) (x,y,())
    neg := fun x => Fraction.neg.run p fuel l (x,())
    div := fun x y => Fraction.div.run p fuel (Fraction.links p fuel l) (x,y,()) }

def api (p fuel : ℕ) (l : Links) := Ops.methods p fuel (frame p fuel l)

lemma record (p fuel : ℕ) (l : Links) : Ops.Record (frame p fuel l) :=
  ⟨rfl,rfl,by nofun⟩

lemma outcome (a : ℚ) : Good Overflow rep (Fraction.result a) a := by
  unfold Fraction.result
  split
  · rename_i h
    exact And.intro h rfl
  rfl

theorem laws (p : ℕ) (l : Links) (hf : 512 ≤ fuel) :
    Ops.RecordLaws Overflow rep (frame p fuel l).supplied := by
  refine ⟨⟨by decide,rfl⟩,⟨by decide,rfl⟩,?_,?_,?_,?_,?_,?_⟩
  · intro n hn
    have h := Fraction.int_correct p fuel l n hn
    change Good Overflow rep (Fraction.int.run p fuel l (n,())) _
    rw [h.1]
    exact And.intro h.2 rfl
  · rintro _ _ a b ⟨_,rfl⟩ ⟨_,rfl⟩
    exact ⟨_,Fraction.eql_correct p fuel l a b,decide_eq_true_iff⟩
  · rintro _ _ a b ⟨ha,rfl⟩ ⟨hb,rfl⟩
    change Good Overflow rep (Fraction.add.run _ _ _ _) _
    rw [Fraction.add_correct p fuel l a b hf ha hb]
    exact outcome _
  · rintro _ _ a b ⟨ha,rfl⟩ ⟨hb,rfl⟩
    change Good Overflow rep (Fraction.sub.run _ _ _ _) _
    rw [Fraction.sub_correct p fuel l a b hf ha hb]
    exact outcome _
  · rintro _ a ⟨ha,rfl⟩
    change Good Overflow rep (Fraction.neg.run _ _ _ _) _
    rw [Fraction.neg_correct p fuel l a ha]
    exact outcome _
  rintro _ _ a b ⟨ha,rfl⟩ ⟨hb,rfl⟩
  change Good Overflow rep (Fraction.mul.run _ _ _ _) _
  rw [Fraction.mul_correct p fuel l a b hf ha hb]
  exact outcome _

lemma divides (p : ℕ) (l : Links) (hf : 512 ≤ fuel) :
    ExactDivision Overflow rep (frame p fuel l).supplied := by
  rintro _ _ a b ⟨ha,rfl⟩ ⟨hb,rfl⟩
  have eq : (frame p fuel l).supplied.div (Fraction.pair a) (Fraction.pair b) =
      if b = 0 then .error (.err .divisionByZero) else Fraction.result (a/b) :=
    Fraction.div_correct p fuel l a b hf ha hb
  rw [eq]
  constructor
  · exact fun h => if_pos h
  intro h
  rw [if_neg h]
  exact outcome _

theorem exact_ops (hp : 1 < p) (hw : p ≤ fuel) (hf : 512 ≤ fuel) (l : Links) :
    ExactOps p Overflow rep (api p fuel l) ∧ ExactDivision Overflow rep (api p fuel l) :=
  ⟨Ops.record_ops hp hw (record _ _ _) (laws p l hf),
   Ops.record_division p fuel (record _ _ _) (laws p l hf) (divides p l hf)⟩

end RationalOps
end AtgCheck.Zig.Family
