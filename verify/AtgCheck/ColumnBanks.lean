import AtgCheck.ColumnLift
import AtgCheck.ColumnCost

/-! The four passes are implementable by fixed disjoint windows.
The last pass skips the sorted half-columns on the ends. -/
noncomputable section
namespace AtgCheck.Column
open scoped Classical
open Finset

variable {R : Type} [LinearOrder R] {n r s : ℕ}

structure Bank (g : Fin n → ℕ) (r : ℕ) (k : ℕ) where
  loc : Fin r → Fin n
  strict : StrictMono loc
  on : ∀ i, g (loc i) = k
  all : ∀ i, g i = k → ∃ j, loc j = i

def Sorts (x y : Fin n → R) :=
  (∃ p : Equiv.Perm (Fin n), ∀ i, y i = x (p i)) ∧ Monotone y

variable {g : Fin n → ℕ} {x y : Fin n → R} {k : ℕ}

theorem Pass.read (p : Pass g x y) (b : Bank g r k) :
    Sorts (x ∘ b.loc) (y ∘ b.loc) := by
  refine ⟨?_, fun i j le => p.sorted _ _ (b.strict.monotone le) ((b.on i).trans (b.on j).symm)⟩
  obtain ⟨e,ge,row⟩ := p.perm
  choose f hf using fun j => b.all (e (b.loc j)) ((ge _).trans (b.on j))
  have inj : Function.Injective f := by
    intro i j h
    exact b.strict.injective (e.injective ((hf i).symm.trans
      ((congrArg b.loc h).trans (hf j))))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),
    fun i => (row _).trans (congrArg x (hf i).symm)⟩

theorem Pass.skip (p : Pass g x y) (on : ℕ → Prop)
    (ready : ∀ i j, i ≤ j → g i = g j → ¬ on (g i) → x i ≤ x j) :
    Pass g x (fun i => if on (g i) then y i else x i) := by
  obtain ⟨e,ge,row⟩ := p.perm
  let f i := if on (g i) then e i else i
  have keep (i) : g (f i) = g i := by unfold f; split <;> simp [ge]
  have inj : Function.Injective f := by
    intro i j h
    have eq : g i = g j := (keep i).symm.trans ((congrArg g h).trans (keep j))
    unfold f at h
    rw [eq] at h
    split at h
    · exact e.injective h
    · exact h
  refine ⟨⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),keep,?_⟩,?_⟩
  · intro i
    change _ = x (f i)
    unfold f
    split <;> simp [row]
  intro i j le eq
  rw [← eq]
  split
  · exact p.sorted i j le eq
  exact ready _ _ le eq (by assumption)

def full (hr : 0 < r) (c : Fin s) : Bank (col (n:=r*s) r) r c.val where
  loc j := ⟨j.val + r*c.val,by
    have l := Nat.mul_le_mul_left r c.isLt
    rw [Nat.mul_succ] at l
    omega⟩
  strict i j le := Nat.add_lt_add_right le _
  on i := by
    change (i.val + r*c.val)/r = _
    rw [Nat.add_mul_div_left _ _ hr,Nat.div_eq_of_lt i.isLt,zero_add]
  all i h := by
    refine ⟨⟨i.val%r,Nat.mod_lt _ hr⟩,Fin.ext ?_⟩
    change i.val%r+r*c.val = _
    rw [← h]
    exact Nat.mod_add_div _ _

def stripes (c : Fin s) : Bank (stripe (n:=r*s) s) r c.val where
  loc i := slot i c
  strict _ _ h := slot_lt h c c
  on i := stripe_slot i c
  all i h := by
    obtain ⟨⟨j,a⟩,rfl⟩ := finProdFinEquiv.surjective i
    change stripe s (slot j a) = _ at h
    rw [stripe_slot] at h
    exact ⟨j,by rw [Fin.ext h]; rfl⟩

def shifted (hr : 0 < r) (even : r/2+r/2=r) (c : Fin (s-1)) :
    Bank (half (n:=r*s) r) r (c.val+1) where
  loc i := ⟨i.val+r/2+r*c.val,by
    have l := Nat.mul_le_mul_left r (show c.val+2≤s by omega)
    rw [mul_add,mul_two] at l
    omega⟩
  strict i j le := Nat.add_lt_add_right (Nat.add_lt_add_right le _) _
  on i := by
    change (i.val+r/2+r*c.val+r/2)/r = _
    rw [show i.val+r/2+r*c.val+r/2=i.val+r*(c.val+1) by rw [mul_add,mul_one];omega,
      Nat.add_mul_div_left _ _ hr,Nat.div_eq_of_lt i.isLt,zero_add]
  all i h := by
    let t := i.val+r/2
    refine ⟨⟨t%r,Nat.mod_lt _ hr⟩,Fin.ext ?_⟩
    change t%r+r/2+r*c.val = i.val
    have e := Nat.mod_add_div t r
    change t/r=c.val+1 at h
    rw [h,mul_add,mul_one] at e
    unfold t at *
    omega

def active (s c : ℕ) := 0 < c ∧ c < s

lemma endpoints (hr : 0 < r) (i j : Fin (r*s))
    (same : half r i = half r j) (out : ¬ active s (half r i)) : col r i = col r j := by
  unfold active at out
  by_cases e : half r i = 0
  · have a := (Nat.div_lt_iff_lt_mul hr).mp (show half r i < 1 by omega)
    have b := (Nat.div_lt_iff_lt_mul hr).mp (show half r j < 1 by omega)
    rw [one_mul] at a b
    exact (Nat.div_eq_of_lt (by omega : i.val<r)).trans (Nat.div_eq_of_lt (by omega : j.val<r)).symm
  have endcol (v : Fin (r*s)) (h : s ≤ half r v) : col r v + 1 = s := by
    have low := (Nat.le_div_iff_mul_le hr).mp h
    have hi := (Nat.div_lt_iff_lt_mul hr).mpr (v.isLt.trans_eq (mul_comm r s))
    have le := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self (v.val / r))
    rw [Nat.succ_mul] at le
    unfold col
    by_contra! fail
    have m := Nat.mul_le_mul_right r (show v.val/r+2≤s by omega)
    rw [add_mul,two_mul] at m
    omega
  exact Nat.succ.inj ((endcol i (by omega)).trans (endcol j (by omega)).symm)

end AtgCheck.Column
