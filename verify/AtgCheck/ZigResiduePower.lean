import AtgCheck.ZigResidueArithmetic

/-! The power helper called by PrimeField.div uses only multiplication
and the identity. This file shows its result for every possible
division link, avoiding circular reasoning about the inverse. -/
namespace AtgCheck.Zig.Family.Residue
variable {p fuel m : ℕ} {x y : ℕ} {a b : ZMod m}

def rep (m x : ℕ) (a : ZMod m) : Prop := x = a.val

abbrev Divide := ℕ → ℕ → Result ℕ

def frame (p fuel m : ℕ) (d : Divide) : Frame ℕ where
  profile := .record false
  supplied := {
    zero := 0
    one := 1
    fromInt := (linked p fuel m).primeInt
    eql := fun x y => eql.run p fuel (linked p fuel m) (x,y,())
    add := fun x y => add.run p fuel (linked p fuel m) (x,y,())
    sub := fun x y => sub.run p fuel (linked p fuel m) (x,y,())
    neg := fun x => neg.run p fuel (linked p fuel m) (x,())
    mul := fun x y => mul.run p fuel (linked p fuel m) (x,y,())
    div := d }

theorem record (p fuel m : ℕ) (d : Divide) : Ops.Record (frame p fuel m d) :=
  ⟨rfl,rfl,by nofun⟩

theorem laws [Fact (1 < m)] (p fuel : ℕ) (d : Divide) (hm : Fits 32 m) :
    Ops.RecordLaws Never (rep m) (frame p fuel m d).supplied := by
  refine ⟨ZMod.val_zero.symm,(ZMod.val_one m).symm,?_,?_,?_,?_,?_,?_⟩
  · intro n _
    simp only [frame,int_call p fuel hm]
    rfl
  · rintro _ _ a b rfl rfl
    exact eql_correct p fuel m a b hm
  · rintro _ _ a b rfl rfl
    simp only [frame,add_correct p fuel m a b hm]
    rfl
  · rintro _ _ a b rfl rfl
    simp only [frame,sub_correct p fuel m a b hm]
    rfl
  · rintro _ a rfl
    simp only [frame,neg_correct p fuel m a hm]
    rfl
  rintro _ _ a b rfl rfl
  simp only [frame,mul_correct p fuel m a b hm]
  rfl

theorem powered [Fact (1 < m)] (hp : 1 < p) (hf : p ≤ fuel)
    (hm : Fits 32 m) (d : Divide) (a : ZMod m) {n : ℕ} (hn : Fits p n) :
    (Ops.methods p fuel (frame p fuel m d)).pow a.val n = .ok (a^n).val := by
  have ops := Ops.record_ops hp hf (record p fuel m d) (laws p fuel d hm)
  obtain ⟨x,hx,rfl⟩ := (ops.pow (a := a) (x := a.val) hn rfl).total
  exact hx

end AtgCheck.Zig.Family.Residue
