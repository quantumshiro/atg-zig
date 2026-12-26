import AtgCheck.Displace

/-! Binary intersections on an arc. Two high residues are in the
same bundle exactly when they share both endpoint groups. -/
namespace AtgCheck.Repack.Stripe
open Finset
open scoped Classical
variable {x y a b d : ℕ}

theorem shift (x c a : ℕ) :
    (x ^^^ c) / 2^a = (x/2^a) ^^^ (c/2^a) := by
  simp only [← Nat.shiftRight_eq_div_pow]
  exact Nat.eq_of_testBit_eq fun i => by simp only [Nat.testBit_shiftRight,Nat.testBit_xor]

theorem residue (x c a : ℕ) :
    (x ^^^ c)%2^a = (x%2^a) ^^^ (c%2^a) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_xor]
  by_cases hi : i<a <;> simp [hi]

lemma refine_eq (ab : a ≤ b) (h : x/2^a = y/2^a) : x/2^b = y/2^b := by
  have q : 2^a * 2^(b-a) = 2^b := by rw [← pow_add,Nat.add_sub_of_le ab]
  rw [← q,← Nat.div_div_eq_div_mul,h,Nat.div_div_eq_div_mul]

theorem intersection (x y c a b : ℕ) :
    (x/2^a=y/2^a ∧ (x ^^^ c)/2^b=(y ^^^ c)/2^b) ↔
      x/2^(min a b)=y/2^(min a b) := by
  rw [shift,shift,Nat.xor_left_inj]
  constructor
  · intro h
    rcases le_total a b with e|e
    · rw [min_eq_left e];exact h.1
    · rw [min_eq_right e];exact h.2
  · exact fun h => ⟨refine_eq (min_le_left ..) h,refine_eq (min_le_right ..) h⟩

def parts (a b : ℕ) := 2^(a-min a b)
lemma product (a b : ℕ) : 2^(min a b)*parts a b = 2^a := by
  rw [parts,← pow_add,Nat.add_sub_of_le (min_le_left ..)]

lemma small (hd : 1≤d) (ratio : 2^a ≤ 4*d*2^b) : parts a b ≤ 4*d := by
  rcases le_total a b with h|h
  · rw [parts,min_eq_left h,Nat.sub_self,pow_zero]
    omega
  have u := product a b
  rw [min_eq_right h] at u
  exact Nat.le_of_mul_le_mul_left (u.le.trans (ratio.trans_eq (mul_comm ..))) (by positivity)

lemma label {x y : ℕ} (same : x / 2^a = y / 2^a)
    (modulo : (x / 2^(min a b)) % parts a b = (y / 2^(min a b)) % parts a b) :
    x/2^(min a b) = y/2^(min a b) := by
  have t (v : ℕ) := Nat.div_add_mod (v/2^(min a b)) (parts a b)
  have e := t x
  have f := t y
  rw [Nat.div_div_eq_div_mul,product,same,modulo] at e
  rw [Nat.div_div_eq_div_mul,product] at f
  exact e.symm.trans f

theorem leaves {s : Finset ℕ} (c u : ℕ) (hd : 1≤d) (ratio : 2^a ≤ 4*d*2^b)
    (same : ∀ i ∈ s, i/2^a=u)
    (apart : Set.InjOn (fun i => (i ^^^ c)/2^b) ↑s) : s.card ≤ 4*d := by
  let code (i : ℕ) := (i / 2^(min a b)) % parts a b
  have h : Set.InjOn code ↑s := by
    intro i hi j hj equal
    have p := (same i hi).trans (same j hj).symm
    exact apart hi hj ((intersection i j c a b).mpr (label (b:=b) p equal)).2
  rw [← card_range (4*d)]
  exact card_le_card_of_injOn code (fun _ _ =>
    mem_range.mpr ((Nat.mod_lt _ (show 0<parts a b by unfold parts;positivity)).trans_le
      (small hd ratio))) h

end AtgCheck.Repack.Stripe
