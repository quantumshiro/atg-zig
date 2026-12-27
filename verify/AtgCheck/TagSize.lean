import AtgCheck.TagCost

/-! The linear times polylogarithmic size estimate (11.1).
The constant c bounds both word length and padded height in
multiples of the short call height g. All inequalities are integral. -/
namespace AtgCheck.Tag.Cost
open Column
variable {g w c r z : ℕ}

lemma parcel (hg : 0 < g) (h : z ≤ 6*c*g) :
    z ≤ (z+g-1)/g*g ∧ (z+g-1)/g ≤ 6*c := by
  constructor
  · have q := Nat.mod_add_div (z+g-1) g
    have r := Nat.mod_lt (z+g-1) hg
    rw [mul_comm]
    omega
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hg,Nat.succ_mul]
  omega

namespace Processor
variable (p : Processor)

def rows (g : ℕ) := max (2^g) p.count
def height (g : ℕ) := Nat.clog 2 (p.rows g)
def device (g w calls : ℕ) : Sorter :=
  ⟨g,w,p.height g,calls,(p.raw+1+p.height g+g-1)/g⟩
def space (g : ℕ) := p.instructions+2^g

structure Suitable (g w c : ℕ) : Prop where
  short : 4 ≤ g
  bits : 5 ≤ p.b
  wider : g ≤ w
  positive : 0 < c
  width : p.b ≤ c*g
  length : p.rows g ≤ (2^g)^c

lemma padded : p.rows g ≤ 4*p.space g := by
  unfold rows space
  apply max_le
  · exact (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ (by decide))
  exact p.records.trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))

variable {p}
lemma Suitable.height (h : p.Suitable g w c) : p.height g ≤ c*g := by
  rw [Processor.height,Nat.clog_le_iff_le_pow (by decide : 1 < 2),mul_comm,pow_mul]
  exact h.length

lemma Suitable.enough (h : p.Suitable g w c) (calls : ℕ) :
    (p.device g w calls).stride p ≤ (p.device g w calls).fields*g ∧
      (p.device g w calls).fields ≤ 6*c := by
  have len := h.height
  have width := h.width
  have limit := h.bits
  apply parcel (by have := h.short;omega)
  change p.raw+1+p.height g ≤ 6*c*g
  unfold raw
  rw [mul_assoc]
  omega

lemma Suitable.overhead (h : p.Suitable g w c) {d : Column.Work}
    (plan : Column.Plan g (p.height g) d) :
    (p.device g w d.calls).gates p+(p.device g w d.calls).ports ≤
      2+16*p.space g+4032*p.space g*w*c^9 := by
  have le : 2^g ≤ p.rows g := le_max_left _ _
  have size := (pad_size h.short le).2
  have slots := (plan.fixed h.short le h.length).2
  have ⟨fits,fs⟩ := h.enough d.calls
  apply ((p.device g w d.calls).sort_bound p h.wider fits).trans
  change 2+2*2^(p.height g)+21*(d.calls*2^g)*((p.device g w d.calls).fields*w) ≤ _
  have padded : 2^(p.height g) ≤ 8*p.space g := by
    change 2^(p.height g) < _ at size
    have := p.padded (g:=g)
    omega
  have amount : d.calls*2^g ≤ 8*(4*p.space g)*c^8 :=
    slots.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p.padded))
  have q := Nat.mul_le_mul (Nat.mul_le_mul_left 21 amount) (Nat.mul_le_mul_right w fs)
  linarith only [padded,q]

lemma Suitable.cost (h : p.Suitable g w c) {d : Column.Work}
    (plan : Column.Plan g (p.height g) d) :
    (p.device g w d.calls).total p ≤ 6+5000*p.space g*w*c^9*(1+p.levels) := by
  let m := p.space g*w*c^9*(1+p.levels)
  have v : 0 < w := lt_of_lt_of_le (by have := h.short;omega) h.wider
  have cp := h.positive
  have small : p.space g*w*c^9 ≤ m := Nat.le_mul_of_pos_right _ (by omega)
  have slots : p.space g ≤ m :=
    (Nat.le_mul_of_pos_right _ v).trans ((Nat.le_mul_of_pos_right _ (pow_pos cp 9)).trans small)
  have cost : p.instructions*p.b*(1+p.levels) ≤ m := by
    apply Nat.mul_le_mul_right
    calc
      _ ≤ p.space g * (c*w) := Nat.mul_le_mul (Nat.le_add_right ..)
        (h.width.trans (Nat.mul_le_mul_left _ h.wider))
      _ = p.space g * w * c := by ring
      _ ≤ p.space g * w * c^9 := Nat.mul_le_mul_left _ (Nat.le_pow (by decide))
  have overhead := h.overhead plan
  have base := p.local_bound h.bits
  unfold Sorter.total
  unfold m at *
  linarith only [base,overhead,slots,cost,small,Nat.zero_le (p.space g*w*c^9*(1+p.levels))]

theorem size (h : p.Suitable g w c) :
    ∃ d, Column.Plan g (p.height g) d ∧ d.layers ≤ 4*c^8 ∧
      (p.device g w d.calls).total p ≤ 6+5000*p.space g*w*c^9*(1+p.levels) := by
  have le : 2^g ≤ p.rows g := le_max_left _ _
  obtain ⟨d,plan⟩ := Column.make h.short (pad_size h.short le).1
  exact ⟨d,plan,(plan.fixed h.short le h.length).1,h.cost plan⟩

end Processor
end AtgCheck.Tag.Cost
