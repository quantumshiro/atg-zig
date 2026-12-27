import AtgCheck.ZigGenericRecords
import AtgCheck.ZigDyadCombine

/-! Ops(Dyadic) linked to the concrete exact source methods. A
nonzero-divisor failure can additionally report that an exact
quotient is outside the dyadics. -/
namespace AtgCheck.Zig.Family
open Scalar
variable {p fuel : ℕ} {l : Links} {x y : Pair} {a b : ℚ}
namespace DyadicOps

def rep (x : Pair) (a : ℚ) : Prop := Dyad.Valid x ∧ Dyad.value x = a

def frame (p fuel : ℕ) (l : Links) : Frame Pair where
  profile := .dyadic
  init := fun n e => Dyad.init.run p fuel (Dyad.base p fuel l) (n,e,())
  supplied := {
    zero := (0,0)
    one := (1,0)
    fromInt := fun n => Dyad.init.run p fuel (Dyad.base p fuel l) (n,0,())
    eql := fun x y => Dyad.eql.run p fuel l (x,y,())
    add := fun x y => Dyad.add.run p fuel (Dyad.arithmetic p fuel l) (x,y,())
    sub := fun x y => Dyad.sub.run p fuel (Dyad.arithmetic p fuel l) (x,y,())
    mul := fun x y => Dyad.mul.run p fuel (Dyad.base p fuel l) (x,y,())
    neg := fun x => Dyad.neg.run p fuel l (x,())
    div := fun x y => Dyad.div.run p fuel (Dyad.base p fuel l) (x,y,()) }

def api (p fuel : ℕ) (l : Links) := Ops.methods p fuel (frame p fuel l)

lemma record (p fuel : ℕ) (l : Links) : Ops.Record (frame p fuel l) :=
  ⟨rfl,rfl,fun _ _ => rfl⟩

lemma outcome (a : ℚ) : Good Overflow rep (Dyad.result a) a := by
  classical
  unfold Dyad.result
  split
  · rename_i h
    exact h.choose_spec
  rfl

theorem laws (p fuel : ℕ) (l : Links) :
    Ops.RecordLaws Overflow rep (frame p fuel l).supplied := by
  have h1 : Dyad.Valid (1,0) := ⟨Dyad.of_odd odd_one 0,by unfold Dyad.FitsPair SignedFits; decide⟩
  refine ⟨⟨Dyad.zero_valid,Dyad.value_zero 0⟩,⟨h1,by change Dyad.value (1,0) = 1; simp [Dyad.value]⟩,?_,?_,?_,?_,?_,?_⟩
  · intro n hn
    change Good Overflow rep (Dyad.init.run p fuel (Dyad.base p fuel l) (n,0,())) _
    have he : SignedFits 32 0 := by unfold SignedFits; decide
    rw [Dyad.init_correct p fuel l n 0 hn he,show Dyad.value (n,0) = (n:ℚ) by simp [Dyad.value]]
    exact outcome _
  · rintro x y _ _ ⟨hx,rfl⟩ ⟨hy,rfl⟩
    exact ⟨_,Dyad.eql_correct p fuel l x y hx.1 hy.1,decide_eq_true_iff⟩
  · rintro x y _ _ ⟨hx,rfl⟩ ⟨hy,rfl⟩
    change Good Overflow rep (Dyad.add.run _ _ _ _) _
    rw [Dyad.add_correct p fuel l x y hx hy]
    exact outcome _
  · rintro x y _ _ ⟨hx,rfl⟩ ⟨hy,rfl⟩
    change Good Overflow rep (Dyad.sub.run _ _ _ _) _
    rw [Dyad.sub_correct p fuel l x y hx hy]
    exact outcome _
  · rintro x _ ⟨hx,rfl⟩
    change Good Overflow rep (Dyad.neg.run _ _ _ _) _
    rw [Dyad.neg_correct p fuel l x hx]
    exact outcome _
  rintro x y _ _ ⟨hx,rfl⟩ ⟨hy,rfl⟩
  change Good Overflow rep (Dyad.mul.run _ _ _ _) _
  rw [Dyad.mul_correct p fuel l x y hx hy]
  exact outcome _

lemma divides (p fuel : ℕ) (l : Links) :
    ExactDivision (DivisionError Overflow) rep (frame p fuel l).supplied := by
  classical
  rintro x y _ _ ⟨hx,rfl⟩ ⟨hy,rfl⟩
  have eq : (frame p fuel l).supplied.div x y = Dyad.division (Dyad.value x) (Dyad.value y) :=
    Dyad.div_correct p fuel l x y hx hy
  rw [eq,Dyad.division]
  constructor
  · exact fun h => if_pos h
  intro h
  rw [if_neg h]
  split
  · exact (outcome _).weaken fun _ e => Or.inl e
  exact Or.inr rfl

theorem exact_ops (hp : 1 < p) (hw : p ≤ fuel) (l : Links) :
    ExactOps p Overflow rep (api p fuel l) ∧
      ExactDivision (DivisionError Overflow) rep (api p fuel l) :=
  ⟨Ops.record_ops hp hw (record _ _ _) (laws p fuel l),
   Ops.record_division p fuel (record _ _ _) (laws p fuel l) (divides p fuel l)⟩

end DyadicOps
end AtgCheck.Zig.Family
