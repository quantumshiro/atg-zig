import AtgCheck.ZigDigits

/-! All-input encoder theorem. An index may fit even if the full
product of dimensions would not. Only the index needs to fit. -/
namespace AtgCheck.Zig
open Kernels

namespace Encode
variable {p n b : ℕ} {ds cs : List ℕ}

theorem scan_success (hn : Fits p n) :
    scan p n ds cs = .ok b ↔ Digits ds cs ∧ b = n * ds.prod + position ds cs ∧ Fits p b := by
  induction ds generalizing n cs with
  | nil =>
    cases cs with
    | nil => simp [scan,Digits.nil,position,eq_comm]; exact fun e => e.symm ▸ hn
    | cons => exact ⟨fun e => (nomatch e),fun h => nomatch h.1⟩
  | cons d ds ih =>
    cases cs with
    | nil => exact ⟨fun e => (nomatch e),fun h => nomatch h.1⟩
    | cons i cs =>
      have hidx : n * (d::ds).prod + position (d::ds) (i::cs) =
          (n*d+i)*ds.prod + position ds cs := by
        rw [position,List.prod_cons,add_mul,mul_assoc,add_assoc]
      rw [scan,step,hidx]
      by_cases h : i < d
      · rw [if_pos h]
        by_cases q : n*d+i < 2^p
        · rw [if_pos q,ok_bind,ih q]
          exact ⟨fun e => ⟨.cons h e.1,e.2⟩,fun e => by
            cases e.1 with
            | cons _ g => exact ⟨g,e.2⟩⟩
        rw [if_neg q,err_bind]
        refine ⟨fun e => (nomatch e),fun e => ?_⟩
        cases e.1 with
        | cons _ g =>
          have pos := g.positive
          have le : n*d+i ≤ b :=
            (Nat.le_mul_of_pos_right _ pos).trans
              ((Nat.le_add_right _ (position ds cs)).trans_eq e.2.1.symm)
          exact (q (le.trans_lt e.2.2)).elim
      rw [if_neg h,err_bind]
      refine ⟨fun e => (nomatch e),fun e => ?_⟩
      cases e.1 with
      | cons l => exact (h l).elim

theorem success : index p ds cs = .ok b ↔ Digits ds cs ∧ b = position ds cs ∧ Fits p b := by
  by_cases h : ds.length = cs.length
  · rw [index,if_pos h,scan_success (by unfold Fits; positivity)]
    simp
  rw [index,if_neg h]
  exact ⟨fun e => (nomatch e),fun e => (h e.1.lengths).elim⟩

def Correct (fnc : Fn Encode .word) : Prop :=
  ∀ p fuel links (ds cs : List ℕ),
    let out := fnc.run p fuel links (ds,cs,())
    out.1 = (ds,cs,()) ∧ out.2 = index p ds cs ∧
      ∀ b, out.2 = .ok b ↔ Digits ds cs ∧ b = position ds cs ∧ Fits p b

theorem correct : Correct encode := by
  intro p fuel links ds cs
  rw [execute]
  exact ⟨rfl,rfl,fun _ => success⟩

end Encode
end AtgCheck.Zig
