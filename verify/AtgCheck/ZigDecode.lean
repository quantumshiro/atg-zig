import AtgCheck.ZigDecodeSuffix

/-! All-input decoder theorem and both round trips, including the
empty tensor format, arbitrary initial output entries and every
sufficient loop budget. -/
namespace AtgCheck.Zig
open Kernels

namespace Decode
variable {p fuel x : ℕ} {ds cs : List ℕ} {bs : Buffer ℕ}

theorem hit (shape : ds.length = bs.length) (h : x < ds.prod) :
    ∃ cs, Digits ds cs ∧ position ds cs = x ∧ index ds x bs = (cs.map some,.ok ()) := by
  obtain ⟨v,⟨g,t⟩,w⟩ := writes x shape (Nat.zero_le _ |>.trans_lt h)
  rw [Nat.div_eq_of_lt h,zero_mul,zero_add] at t
  exact ⟨v,g,t.symm,by rwa [if_pos h] at w⟩

theorem decode_position (shape : ds.length = bs.length) (g : Digits ds cs) :
    index ds (position ds cs) bs = (cs.map some,.ok ()) := by
  obtain ⟨c,u,e,t⟩ := hit shape g.bound
  exact (u.unique g e) ▸ t

def Correct (fnc : Fn Decode .void) : Prop :=
  ∀ p fuel f (ds : List ℕ) (x : ℕ) (bs : Buffer ℕ), 0 < p → ds.length ≤ fuel →
    let out := fnc.run p fuel f (ds,x,bs,())
    out = pack ds x (index ds x bs) ∧
    (out.2 = .ok () ↔ ds.length = bs.length ∧ x < ds.prod) ∧
    (out.2 = .ok () → ∃ cs, Digits ds cs ∧ position ds cs = x ∧
      out.1 = (ds,x,cs.map some,())) ∧
    (ds.length = bs.length → 0 < ds.prod → ∃ cs, Remainder ds cs x ∧
      out.1 = (ds,x,cs.map some,()))

theorem correct : Correct decode := by
  intro p fuel f ds x bs hp enough
  rw [execute hp f _ _ _ enough]
  refine ⟨rfl,success ds x bs,fun eq => ?_,fun shape pos => ?_⟩
  · obtain ⟨shape,h⟩ := (success ds x bs).mp eq
    obtain ⟨cs,g,t,u⟩ := hit shape h
    exact ⟨cs,g,t,by simp only [u,pack]⟩
  obtain ⟨cs,g,t⟩ := writes x shape pos
  exact ⟨cs,g,by simp only [t,pack]⟩

end Decode

def Inverses (enc : Fn Encode .word) (dec : Fn Decode .void) : Prop :=
  ∀ p fuel f (ds : List ℕ) (bs : Buffer ℕ), 0 < p → ds.length ≤ fuel → ds.length = bs.length →
    (∀ cs x, (enc.run p fuel f (ds,cs,())).2 = .ok x →
      dec.run p fuel f (ds,x,bs,()) = ((ds,x,cs.map some,()),.ok ())) ∧
    (∀ x, Fits p x → x < ds.prod → ∃ cs,
      dec.run p fuel f (ds,x,bs,()) = ((ds,x,cs.map some,()),.ok ()) ∧
        (enc.run p fuel f (ds,cs,())).2 = .ok x)

theorem inverse : Inverses encode decode := by
  intro p fuel f ds bs hp enough shape
  constructor
  · intro cs x eq
    rw [Encode.execute] at eq
    obtain ⟨g,rfl,_⟩ := Encode.success.mp eq
    rw [Decode.execute hp f _ _ _ enough,Decode.decode_position shape g]
    rfl
  intro x fit h
  obtain ⟨cs,g,t,u⟩ := Decode.hit shape h
  refine ⟨cs,?_,?_⟩
  · rw [Decode.execute hp f _ _ _ enough,u]
    rfl
  rw [Encode.execute]
  exact Encode.success.mpr ⟨g,t.symm,fit⟩

end AtgCheck.Zig
