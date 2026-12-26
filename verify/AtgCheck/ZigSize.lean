import AtgCheck.ZigSizeRun

/-! Every success gives the exact product of positive dimensions.
A failure identifies a first invalid prefix, even when a later
zero would make the full product small. -/
namespace AtgCheck.Zig
open Kernels

namespace Size
variable {n p b : ℕ}

def Report (p n : ℕ) (ds : List ℕ) : Result ℕ → Prop
  | .ok v => v = n * ds.prod ∧ 0 < v ∧ Fits p v
  | .error (.err .invalidDimension) =>
    ∃ l r, ds = l ++ 0::r ∧ 0 < n * l.prod ∧ Fits p (n * l.prod)
  | .error (.err .overflow) =>
    ∃ l d r, ds = l ++ d::r ∧ 0 < n * l.prod ∧ Fits p (n * l.prod) ∧
      2^p ≤ n * l.prod * d
  | _ => False

lemma report (hn : 0 < n) (h : Fits p n) (ds : List ℕ) :
    Report p n ds (product p n ds) := by
  induction ds generalizing n with
  | nil => exact ⟨by simp,hn,h⟩
  | cons d ds ih =>
    rw [product]
    by_cases q : d = 0
    · subst d
      rw [if_pos rfl]
      exact ⟨[],ds,rfl,by simpa using hn,by simpa using h⟩
    rw [if_neg q]
    by_cases t : n*d < 2^p
    · rw [if_pos t]
      have a := ih (Nat.mul_pos hn (Nat.pos_of_ne_zero q)) t
      generalize product p (n*d) ds = o at a ⊢
      cases o with
      | ok v => simpa [Report,mul_assoc] using a
      | error e =>
        cases e with
        | trap | timeout => exact a.elim
        | err k =>
          cases k <;> try exact a.elim
          · obtain ⟨l,v,b,rfl,j,s,c⟩ := a
            exact ⟨d::l,v,b,rfl,by simpa [mul_assoc] using j,by simpa [mul_assoc] using s,
              by simpa [mul_assoc] using c⟩
          obtain ⟨l,b,rfl,j,s⟩ := a
          exact ⟨d::l,b,rfl,by simpa [mul_assoc] using j,by simpa [mul_assoc] using s⟩
    rw [if_neg t]
    exact ⟨[],d,ds,rfl,by simpa using hn,by simpa using h,by simpa using le_of_not_gt t⟩

theorem success (hn : 0 < n) (h : Fits p n) (ds : List ℕ) :
    product p n ds = .ok b ↔ b = n * ds.prod ∧ 0 < b ∧ Fits p b := by
  constructor
  · intro t
    simpa only [t,Report] using report hn h ds
  rintro ⟨rfl,u,v⟩
  have a := report hn h ds
  generalize product p n ds = o at a ⊢
  cases o with
  | ok b => exact congrArg Except.ok a.1
  | error e =>
    cases e with
    | trap | timeout => exact a.elim
    | err k =>
      cases k <;> try exact a.elim
      · obtain ⟨l,d,r,rfl,_,_,c⟩ := a
        simp only [List.prod_append,List.prod_cons,← mul_assoc] at u v
        have pr : 0 < r.prod := Nat.pos_of_mul_pos_left u
        exact (not_lt_of_ge (c.trans (Nat.le_mul_of_pos_right _ pr)) v).elim
      obtain ⟨l,r,rfl,_⟩ := a
      simp at u

def Correct (fnc : Fn Size .word) : Prop :=
  ∀ p fuel links (ds : List ℕ), 0 < p →
    let out := fnc.run p fuel links (ds,())
    out.1 = (ds,()) ∧ out.2 = product p 1 ds ∧ Report p 1 ds out.2 ∧
      ∀ b, out.2 = .ok b ↔ b = ds.prod ∧ 0 < b ∧ Fits p b

theorem correct : Correct size := by
  intro p fuel links ds hp
  have one : Fits p 1 := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hp.ne'
  rw [execute hp]
  exact ⟨rfl,rfl,report Nat.one_pos one ds,fun _ => by simpa using success Nat.one_pos one ds⟩

end Size
end AtgCheck.Zig
