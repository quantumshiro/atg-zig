import AtgCheck.ZigDecodeRun

/-! Symbolic effect of any positive suffix. Its digits replace the
corresponding slots regardless of their initial contents, and the
quotient is passed to the earlier dimensions. -/
namespace AtgCheck.Zig
open Kernels

namespace Decode

def Remainder (ds cs : List ℕ) (x : ℕ) :=
  Digits ds cs ∧ x = x / ds.prod * ds.prod + position ds cs

private lemma extend {ds cs : List ℕ} {x d : ℕ}
    (hd : 0 < d) (h : Remainder ds cs (x/d)) :
    Remainder (ds ++ [d]) (cs ++ [x%d]) x := by
  refine ⟨h.1.snoc (Nat.mod_lt _ hd),?_⟩
  rw [List.prod_append,List.prod_cons,List.prod_nil,mul_one,h.1.append_pos]
  have a := congrArg (fun z => z*d + x%d) h.2
  simp only [Nat.div_div_eq_div_mul,add_mul,mul_assoc,add_assoc] at a
  rw [mul_comm d ds.prod] at a
  exact (by rw [← a,Nat.mul_comm,Nat.div_add_mod])

theorem suffix (ds : List ℕ) (bs : Buffer ℕ) (x : ℕ)
    (h : bs.length = ds.length) (pos : 0 < ds.reverse.prod) :
    ∃ cs, Remainder ds.reverse cs x ∧
      ∀ pre ys out, scan (ds++pre) (bs++ys) x out =
        scan pre ys (x/ds.reverse.prod) (cs.map some ++ out) := by
  induction ds generalizing bs x with
  | nil =>
    have e : bs = [] := List.length_eq_zero_iff.mp h
    subst bs
    exact ⟨[],⟨.nil,by simp [position]⟩,by simp⟩
  | cons d ds ih =>
    cases bs with
    | nil => simp at h
    | cons o bs =>
      rw [List.reverse_cons,List.prod_append,List.prod_cons,List.prod_nil,mul_one] at pos
      have hd : 0 < d := Nat.pos_of_mul_pos_left pos
      obtain ⟨cs,g,t⟩ := ih bs (x/d) (Nat.succ.inj h) (Nat.pos_of_mul_pos_right pos)
      rw [List.reverse_cons]
      refine ⟨cs ++ [x%d],extend hd g,fun pre ys out => ?_⟩
      simp only [List.cons_append,scan,if_neg hd.ne',t,List.prod_append,List.prod_cons,
        List.prod_nil,one_mul,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
        List.nil_append,Nat.div_div_eq_div_mul,Nat.mul_comm d]

theorem writes {ds : List ℕ} {bs : Buffer ℕ} (x : ℕ)
    (shape : ds.length = bs.length) (pos : 0 < ds.prod) :
    ∃ cs, Remainder ds cs x ∧
      index ds x bs =
        (cs.map some,if x < ds.prod then .ok () else .error (.err .invalidIndex)) := by
  obtain ⟨cs,g,t⟩ := suffix ds.reverse bs.reverse x
    (by simpa using shape.symm) (by simpa using pos)
  rw [List.reverse_reverse] at g t
  refine ⟨cs,g,?_⟩
  rw [index,if_pos shape]
  have e := t [] [] []
  simpa [scan,Nat.div_eq_zero_iff_lt pos] using e

theorem before_zero (ds tail : List ℕ) (bs rest : Buffer ℕ) (o : Option ℕ) (x : ℕ)
    (l : ds.length = bs.length) (r : tail.length = rest.length) (pos : 0 < tail.prod) :
    ∃ cs, Remainder tail cs x ∧
      index (ds++0::tail) x (bs++o::rest) = (bs++o::cs.map some,.error (.err .invalidDimension)) := by
  obtain ⟨cs,g,t⟩ := suffix tail.reverse rest.reverse x
    (by simpa using r.symm) (by simpa using pos)
  rw [List.reverse_reverse] at g t
  refine ⟨cs,g,?_⟩
  rw [index,if_pos (by simp [l,r])]
  simp only [List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append,t]
  simp [scan]

end Decode
end AtgCheck.Zig
